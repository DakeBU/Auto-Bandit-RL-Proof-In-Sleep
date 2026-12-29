import BanditRLProof.RL.EmpiricalDirection
import BanditRLProof.RL.WeightedDeviations

/-!
Agarwal et al., June 27, 2026, pp. 26–32. The optimal table estimate and its sample requirement.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
/-- Absorb the intermediate three-quarter power into the square-root and linear terms. -/
theorem rate_budget {B z : ℝ} (hb : 1 ≤ B) (hz : 0 ≤ z) :
    12 * Real.sqrt z * Real.sqrt (2 * B^3) +
      (12*B*z^((3:ℝ)/4) + 12*B^2*z) * B ≤
      Real.sqrt (576 * B^3 * z) + 576 * B^3 * z := by
  have hb0 : 0 ≤ B := by linarith
  let y := Real.sqrt (B^3*z)
  let a := B^2*z^((3:ℝ)/4)
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have ha : 0 ≤ a := by unfold a; positivity
  have hy2 : y^2 = B^3*z := Real.sq_sqrt (by positivity)
  have he : (z^((3:ℝ)/4))^2 = z * Real.sqrt z := by
    rw [← Real.rpow_mul_natCast hz,Real.sqrt_eq_rpow,
      show (3:ℝ)/4 * ↑(2:ℕ) = 1+1/2 by norm_num,
      Real.rpow_add_of_nonneg hz (by norm_num) (by norm_num), Real.rpow_one]
  have hu : B * Real.sqrt z ≤ y := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hy
    rw [mul_pow,Real.sq_sqrt hz,hy2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb (by decide : 2 ≤ 3)) hz
  have hsq : a^2 ≤ y*y^2 := by
    rw [hy2]
    unfold a
    rw [mul_pow,he]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ B^3*z by positivity)]
  have hmix : 2*a ≤ y + y^2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    nlinarith only [hsq,sq_nonneg (y-y^2)]
  have hlead : 12 * Real.sqrt z * Real.sqrt (2 * B^3) ≤ 18*y := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hz,Real.sq_sqrt (by positivity),mul_pow,hy2]
    linarith only [show 0 ≤ B^3*z by positivity]
  have hroot : Real.sqrt (576 * B^3 * z) = 24*y := by
    rw [show 576 * B^3 * z = 24^2 * (B^3*z) by ring,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 24)]
  rw [hroot]
  unfold a at hmix
  linarith only [hlead,hmix,hy2,sq_nonneg y]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P H : Kernel (S × A) S) [IsMarkovKernel H]
    {r : S × A → ℝ} {γ : ℝ}

/-- Compare the absolute propagated shift to a supersolution of the policy equation. -/
theorem propagate_envelope (hγ : 0 ≤ γ) (hlt : γ < 1) (f : S → A) (v : S → ℝ)
    (u : S × A → ℝ) {a d : ℝ} (ha : 0 ≤ a)
    (he : ∀ x, |rowShift P H v x| ≤ a * u x + d) (x : S × A) :
    let π := Kernel.deterministic f (measurable_of_countable f)
    |propagatedShift P H γ v f x| ≤
      γ * (a * ‖(1 - γ • policyMatrix H π)⁻¹ *ᵥ u‖ + d * (1-γ)⁻¹) := by
  intro π
  let w := (1 - γ • policyMatrix H π)⁻¹ *ᵥ u
  let z := propagatedShift P H γ v f
  let R := fun y => γ * (a*w y + d*(1-γ)⁻¹)
  let c := fun y => γ * (a*u y + d)
  have hw (y : S × A) : w y = u y + γ * ∫ s,w (s,f s) ∂H y := by
    have h := (fixedPoint_iff_resolvent (policyMatrix_stochastic H π) hγ hlt u w).mpr rfl
    have k := congrFun h y
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,policyMatrix_action,π,
      Kernel.deterministic_apply,integral_dirac] at k
    exact k
  have hup (y : S × A) : c y + γ * (∫ s,R (s,f s) ∂H y) ≤ R y := by
    unfold R c
    rw [integral_const_mul,integral_add (table_integrable _ _) (integrable_const _),
      integral_const_mul,integral_const,probReal_univ,one_smul]
    have k := congrArg (fun t : ℝ => γ*a*t) (hw y)
    have l := congrArg (fun t : ℝ => γ*d*t) (mul_inv_cancel₀ (sub_pos.mpr hlt).ne')
    dsimp only at k l
    linarith only [k,l]
  have hlo (y : S × A) :
      |z y| ≤ c y + γ * ∫ s,|z (s,f s)| ∂H y := by
    unfold z c
    rw [shift_step P H hγ hlt v f y]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hγ]
    exact add_le_add (mul_le_mul_of_nonneg_left (he y) hγ)
      (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hγ)
  have b := policy_order H (r := c) hγ hlt f (fun y => |z y|) R hlo hup x
  have m : w x ≤ ‖w‖ := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm w x)
  exact b.trans (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left m ha) le_rfl) hγ)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P H : Kernel (S × A) S) [IsMarkovKernel H]
    {r : S × A → ℝ} {γ : ℝ}

/-- Apply the empirical spread bound for the same selector as in the propagated shift. -/
theorem weighted_error (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (v : S → ℝ) (f : S → A) {z : ℝ} (hz : 0 ≤ z)
    (he : ∀ x, |rowShift P H v x| ≤
      12 * Real.sqrt (rowVariance H
        (stateValue H (Kernel.deterministic f (measurable_of_countable f)) r γ) x * z) +
        (12 / (1-γ) * z ^ ((3:ℝ)/4) + 12 / (1-γ)^2 * z)) (x : S × A) :
    |propagatedShift P H γ v f x| ≤
      γ * Real.sqrt (576 / (1-γ)^3 * z) + 576 * γ / (1-γ)^3 * z := by
  let π := Kernel.deterministic f (measurable_of_countable f)
  let u := fun y => Real.sqrt (rowVariance H (stateValue H π r γ) y)
  let B := (1-γ)⁻¹
  let d := 12*B*z^((3:ℝ)/4) + 12*B^2*z
  have hb : 1 ≤ B := (one_le_inv₀ (sub_pos.mpr hlt)).mpr (by linarith)
  have h (y) : |rowShift P H v y| ≤ 12 * Real.sqrt z * u y + d := by
    apply (he y).trans_eq
    unfold u d B π
    rw [mul_comm _ z,Real.sqrt_mul hz,div_eq_mul_inv (12:ℝ),div_eq_mul_inv (12:ℝ),← inv_pow]
    ring
  have a : 0 ≤ 12 * Real.sqrt z := by positivity
  have b := propagate_envelope P H hγ hlt f v u a h x
  have c := (spread_results H π r γ hr hγ hlt).2.2.2.2
  rw [div_eq_mul_inv,← inv_pow] at c
  apply b.trans
  rw [div_eq_mul_inv (576:ℝ),div_eq_mul_inv (576*γ),← inv_pow]
  have h₁ := mul_le_mul_of_nonneg_left (rate_budget hb hz) hγ
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left c a) hγ
  unfold d u B π at *
  linarith only [h₁,h₂]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Theorem 2.9. Bound each sign before taking the maximum absolute discrepancy. -/
theorem rate_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let z := Real.log (576 * Fintype.card S * Fintype.card A / δ) / N
    ‖topQ P r γ - topQ (sampledKernel X ω) r γ‖ ≤
      γ * Real.sqrt (576 / (1-γ)^3 * z) + 576 * γ / (1-γ)^3 * z := by
  classical
  intro hs ha hx hi hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  obtain ⟨E,me,pe,h⟩ := empirical_results μ P X r γ (δ/48)
    hs ha hx hi hl hr hγ hlt (by positivity) (by linarith)
  refine ⟨E,me,by linarith,?_⟩
  intro ω hw z
  let H := sampledKernel X ω
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith)))
    (Nat.cast_nonneg _)
  have h' := h ω hw
  have hlog : 12 * (Fintype.card S:ℝ) * Fintype.card A / (δ/48) =
      576 * Fintype.card S * Fintype.card A / δ := by ring
  simp only [hlog] at h'
  obtain ⟨f,hf⟩ := optimal_rule P hr hγ hlt
  obtain ⟨g,hg⟩ := optimal_rule H hr hγ hlt
  obtain ⟨hu,hl'⟩ := component_bounds P H r γ ha hr hγ hlt f g hf hg
  have a := weighted_error P H hr hγ hlt (topV P r γ) f hz (h'.1 f hf)
  have b := weighted_error P H hr hγ hlt (topV P r γ) g hz (by
    rw [hg]
    exact h'.2)
  have hc : 0 < 1-γ := sub_pos.mpr hlt
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ γ * Real.sqrt (576 / (1-γ)^3 * z) + 576 * γ / (1-γ)^3 * z)).mpr
  intro x
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨(abs_le.mp (b x)).1.trans (hl' x),(hu x).trans (abs_le.mp (a x)).2⟩
end

section
/-- Turn the value estimate into an accuracy threshold when the tolerance is at most one. -/
theorem sample_budget {m n L γ ε : ℝ} (hm : 0 < m) (hn : 0 < n)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (he : 0 < ε) (he' : ε ≤ 1)
    (h : 2304*m / (1-γ)^3 * (L / ε^2) ≤ m*n) :
    γ * Real.sqrt (576 / (1-γ)^3 * (L/n)) + 576 * γ / (1-γ)^3 * (L/n) ≤ ε := by
  have hd := sub_pos.mpr hlt
  have hu : 576 / (1-γ)^3 * (L/n) ≤ ε^2/4 := by
    apply (mul_le_mul_iff_right₀ hm).mp
    field_simp at h ⊢
    linarith only [h]
  have hr : Real.sqrt (576 / (1-γ)^3 * (L/n)) ≤ ε/2 := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,hu.trans_eq (by ring)⟩
  have hx := mul_le_mul_of_nonneg_left hu hγ
  have hy := mul_le_mul_of_nonneg_left hr hγ
  have a : γ*(ε^2/4) ≤ ε/4 := by
    nlinarith only [mul_le_mul_of_nonneg_right hlt.le (sq_nonneg ε),
      mul_le_mul_of_nonneg_left he' he.le]
  have b : γ*(ε/2) ≤ ε/2 := mul_le_of_le_one_left (by positivity) hlt.le
  rw [show 576*γ/(1-γ)^3*(L/n) = γ*(576/(1-γ)^3*(L/n)) by ring]
  linarith only [hx,hy,a,b,he]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ ε : ℝ)

/-- Theorem 2.6, first part, allowing dependence between different rows. -/
theorem value_sample_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  0 < ε → ε ≤ 1 →
  2304 * (Fintype.card S : ℝ) * Fintype.card A / (1-γ)^3 *
    (Real.log (2304 * Fintype.card S * Fintype.card A / δ) / ε^2) ≤
      (Fintype.card S : ℝ) * Fintype.card A * N →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    ‖topQ (sampledKernel X ω) r γ - topQ P r γ‖ ≤ ε := by
  intro hs ha hx hi hl hr hγ hlt hd hd' he he' h
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  obtain ⟨E,me,pe,b⟩ := rate_results μ P X r γ (δ/4) hs ha hx hi hl hr hγ hlt
    (by positivity) (by linarith)
  refine ⟨E,me,by linarith,?_⟩
  intro ω hw
  have q : 576 * (Fintype.card S:ℝ) * Fintype.card A / (δ/4) =
      2304 * Fintype.card S * Fintype.card A / δ := by ring
  have k := b ω hw
  simp only [q] at k
  rw [norm_sub_rev]
  apply k.trans
  nth_rw 1 [mul_assoc (2304:ℝ) (Fintype.card S) (Fintype.card A)] at h
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact sample_budget (m := Fintype.card S * (Fintype.card A:ℝ)) (by positivity)
    hn hγ hlt he he' h
end

end BanditRLProof.DiscountedRL
