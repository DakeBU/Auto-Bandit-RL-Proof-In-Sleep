import BanditRLProof.RL.BernsteinDirection
import BanditRLProof.RL.VarianceComparison

/-!
Agarwal et al., June 27, 2026, p. 32. Empirical bounds for a fixed true direction.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
/-- Split the variance contribution and absorb the linear Bernstein remainder. -/
theorem empirical_budget {v w z B : ℝ} (hz : 0 ≤ z) (hb : 1 ≤ B)
    (h : v ≤ 2*w + (B^2 * Real.sqrt (18*z) + B^4 * (4*z))) :
    Real.sqrt (2*z) * Real.sqrt v + B * (2*z/3) ≤
      12 * Real.sqrt (w*z) + (12*B*z^((3:ℝ)/4) + 12*B^2*z) := by
  have hb0 : 0 ≤ B := by linarith
  have e : (z^((3:ℝ)/4))^2 = z * Real.sqrt z := by
    rw [← Real.rpow_mul_natCast hz,Real.sqrt_eq_rpow,
      show (3:ℝ)/4 * ↑(2:ℕ) = 1+1/2 by norm_num,
      Real.rpow_add_of_nonneg hz (by norm_num) (by norm_num), Real.rpow_one]
  have hw : w*z ≤ (Real.sqrt (w*z))^2 := (Real.sqrt_le_iff.mp le_rfl).2
  have he : Real.sqrt (18*z) ≤ 5 * Real.sqrt z := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow,Real.sq_sqrt hz]
    exact ⟨by positivity,by linarith⟩
  let a := 2 * Real.sqrt (w*z)
  let b := 4 * B * z^((3:ℝ)/4)
  let c := 3 * B^2 * z
  have ha : 0 ≤ a := by unfold a; positivity
  have hb' : 0 ≤ b := by unfold b; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have h₁ : 2*z*v ≤ a^2 + b^2 + c^2 := by
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*z by positivity)
    have h'' := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*z*B^2 by positivity)
    unfold a b c
    rw [mul_pow (4*B),e]
    linarith only [h',h'',hw,show 0 ≤ z*B^2*Real.sqrt z by positivity,
      show 0 ≤ B^4*z^2 by positivity]
  have h₂ : Real.sqrt (2*z) * Real.sqrt v ≤ a + b + c := by
    rw [← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    linarith only [h₁,mul_nonneg ha hb',mul_nonneg (add_nonneg ha hb') hc]
  have h₃ : B*z ≤ B^2*z := mul_le_mul_of_nonneg_right (by nlinarith) hz
  unfold a b c at *
  linarith only [h₂,h₃,ha,hb',hc]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Corollary 2.14 with one explicit absolute constant for all three terms. -/
theorem empirical_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let H := sampledKernel X ω
    let z := Real.log (12 * Fintype.card S * Fintype.card A / δ) / N
    let D := 12 / (1-γ) * z ^ ((3:ℝ)/4) + 12 / (1-γ)^2 * z
    let bound := fun w : S → ℝ => ∀ x, |rowShift P H (topV P r γ) x| ≤
      12 * Real.sqrt (rowVariance H w x * z) + D
    (∀ f : S → A,
      stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ →
      bound (stateValue H (Kernel.deterministic f (measurable_of_countable f)) r γ)) ∧
    bound (topV H r γ) := by
  intro hs ha hx hi hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  obtain ⟨E,me,pe,he⟩ := bernstein_results μ P X r γ (δ/6)
    hs ha hx hi hl hr hγ hlt (by positivity) (by linarith)
  obtain ⟨F,mf,pf,hf⟩ := variation_results μ P X r γ (δ/2)
    hs ha hx hi hl hr hγ hlt (by positivity) (by linarith)
  refine ⟨E ∩ F,me.inter mf,?_,?_⟩
  · have h := measureReal_union_add_inter (μ := μ) (s := E) mf
    linarith only [h,hd,pe,pf,measureReal_le_one (μ := μ) (s := E ∪ F)]
  let L := Real.log (12 * Fintype.card S * Fintype.card A / δ)
  let z := L / N
  let B := (1-γ)⁻¹
  have hb : 1 ≤ B := (one_le_inv₀ (sub_pos.mpr hlt)).mpr (by linarith)
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith)))
    (Nat.cast_nonneg _)
  have q : Real.log (2 * Fintype.card S * Fintype.card A / (δ/6)) = L := by
    unfold L
    congr 1
    ring
  have q' : Real.log (6 * Fintype.card S * Fintype.card A / (δ/2)) = L := by
    unfold L
    congr 1
    ring
  intro ω hw
  let H := sampledKernel X ω
  have g := hf ω hw.2
  simp only [q',show 18 * L / N = 18 * z by unfold z; ring,
    show 4 * L / N = 4 * z by unfold z; ring] at g
  have bound (w : S → ℝ) (h : ∀ x, rowVariance P (topV P r γ) x ≤
      2 * rowVariance H w x + (B^2*Real.sqrt (18*z) + B^4*(4*z))) (x : S × A) :
      |rowShift P H (topV P r γ) x| ≤ 12 * Real.sqrt (rowVariance H w x * z) +
        (12 / (1-γ) * z ^ ((3:ℝ)/4) + 12 / (1-γ)^2 * z) := by
    have a := he ω hw.1 x
    dsimp only at a
    rw [q,show 2*L/N = 2*z by unfold z; ring,
      show 2*L/(3*N) = 2*z/3 by unfold z; ring] at a
    rw [div_eq_mul_inv (12:ℝ),div_eq_mul_inv (12:ℝ),← inv_pow]
    exact a.trans (empirical_budget hz hb (h x))
  exact ⟨fun f ho => bound _ (g.1 f ho),bound _ g.2⟩
end

end BanditRLProof.DiscountedRL
