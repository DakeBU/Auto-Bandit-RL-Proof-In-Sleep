import BanditRLProof.RL.FreshRegression
/-!
Agarwal et al., June 27, 2026, Assumption 3.4, printed pp. 42-43.
A stage may use any fixed rows whose empirical moment dominates the
scaled reference moment. The reference need only satisfy the design
leverage bound. The single-stage probability statement uses the actual
number of rows.
-/

open Matrix MeasureTheory ProbabilityTheory
open scoped NNReal
namespace BanditRLProof.FixedRegression
variable {X : Type*} {d n : ℕ}

/-- For a given factor at least one, every empirical moment dominates the scaled reference matrix. -/
def covered (φ : X → Fin d → ℝ) (D : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ)
    (H : ℕ) (a : ℕ → Fin n → X) : Prop :=
  1 ≤ κ ∧ ∀ h < H, (moment (φ ∘ a h) - κ⁻¹ • D).PosSemidef

/-- Scaling the reference down multiplies its leverage bound by the coverage factor. -/
theorem scale_cap {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ) (hd : D.PosDef)
    (κ : ℝ) (hk : 0 < κ) (v : Fin d → ℝ) (b : ℝ) (h : v ⬝ᵥ (D⁻¹ *ᵥ v) ≤ b) :
    v ⬝ᵥ ((κ⁻¹ • D)⁻¹ *ᵥ v) ≤ κ * b := by
  letI := invertibleOfNonzero (inv_pos.mpr hk).ne'
  rw [Matrix.inv_smul D κ⁻¹ (isUnit_iff_ne_zero.mpr hd.det_pos.ne'),
    invOf_eq_inv, inv_inv, smul_mulVec, dotProduct_smul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left h hk.le

/-- Offline coverage guarantees full rank and controls every input at every date. -/
theorem coverage_cap :
  ∀ {X : Type*} {d n : ℕ} [NeZero d] (φ : X → Fin d → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) (H : ℕ) (a : ℕ → Fin n → X),
    D.PosDef → (∀ z, φ z ⬝ᵥ (D⁻¹ *ᵥ φ z) ≤ (d:ℝ)) → covered φ D κ H a →
    ∀ h < H,
      let G := moment (φ ∘ a h)
      G.PosDef ∧ ∀ z,
        φ z ⬝ᵥ (G⁻¹ *ᵥ φ z) ≤ κ * d ∧
        ∀ u : Fin d → ℝ, (u ⬝ᵥ φ z)^2 ≤ κ * d * (u ⬝ᵥ (G *ᵥ u)) := by
  intro X d n _ φ D κ H a hd hv hc h hh G
  have hk : 0 < κ := lt_of_lt_of_le zero_lt_one hc.1
  have hp := hd.smul (inv_pos.mpr hk)
  have he : (G - κ⁻¹ • D).PosSemidef := hc.2 h hh
  have hd' : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  refine ⟨by simpa only [add_sub_cancel] using hp.add_posSemidef he, ?_⟩
  intro z
  have hx := scale_cap D hd κ hk _ _ (hv z)
  have hu (u : Fin d → ℝ) := preserve_cap _ G hp he (φ z) u _ (mul_pos hk hd') hx
  exact ⟨(hu 0).1,fun u => (hu u).2⟩

/-- A fresh batch under a fixed leverage cap gives a uniform squared residual guarantee. -/
theorem offline_fit :
  ∀ {X S : Type*} [MeasurableSpace S] {d n : ℕ} [NeZero d]
    (φ : X → Fin d → ℝ) (P : X → Measure S) [∀ z, IsProbabilityMeasure (P z)]
    (r : X → ℝ) (a : Fin n → X) (V : S → ℝ) (l : ℝ) (σ : ℝ≥0) (δ κ : ℝ),
    0 < n → 1 ≤ κ → (moment (φ ∘ a)).PosDef →
    (∀ z, φ z ⬝ᵥ ((moment (φ ∘ a))⁻¹ *ᵥ φ z) ≤ κ * d) →
    Measurable V → (∀ y, V y ∈ Set.Icc l (l+2*σ)) →
    (∃ θ, ∀ z, θ ⬝ᵥ φ z = backup P r V z) → 0 < δ → δ < 1 →
    1 - δ ≤ (rowLaw P a).real {ω | accurate φ P r a V ω
      (κ * d * (σ:ℝ)^2 * (Real.sqrt d + Real.sqrt (2 * Real.log (1/δ)))^2 / n)} := by
  intro X S _ d n _ φ P _ r a V l σ δ κ hn hk hg hv hm hb hlin hδ hd
  obtain ⟨θ,hθ⟩ := hlin
  haveI : NeZero n := ⟨hn.ne'⟩
  have hk' : 0 < κ := lt_of_lt_of_le zero_lt_one hk
  have hd' : 0 < (d:ℝ) := by exact_mod_cast NeZero.pos d
  obtain ⟨hi,hs⟩ := fresh_noise P a V l σ hm hb
  let ξ := fun i (ω : Fin n → S) => V (ω i) - ∫ y, V y ∂P (a i)
  apply (fixed_design (rowLaw P a) (φ ∘ a) θ ξ σ δ hg.isUnit hi hs hδ hd).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro ω hω z
  let y := fun i => r (a i) + V (ω i)
  have he : (fun i => θ ⬝ᵥ (φ ∘ a) i + ξ i ω) = y := by
    funext i
    rw [Function.comp_apply, hθ]
    unfold backup ξ y
    ring
  simp only [Set.mem_setOf_eq,he] at hω
  have hr := pow_le_pow_left₀ (Real.sqrt_nonneg _) hω.1 2
  rw [Real.sq_sqrt (show 0 ≤ loss (φ ∘ a) θ y from by
        unfold loss
        simpa using hg.posSemidef.dotProduct_mulVec_nonneg (estimate (φ ∘ a) y - θ)),
      div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg n)] at hr
  change (estimate (φ ∘ a) y ⬝ᵥ φ z - backup P r V z)^2 ≤ _
  rw [← hθ z, ← sub_dotProduct]
  apply (evaluation_cap _ hg _ _ _ (mul_pos hk' hd') (hv z)).trans
  apply (mul_le_mul_of_nonneg_left hr (mul_pos hk' hd').le).trans
  exact le_of_eq (by ring)

end BanditRLProof.FixedRegression
