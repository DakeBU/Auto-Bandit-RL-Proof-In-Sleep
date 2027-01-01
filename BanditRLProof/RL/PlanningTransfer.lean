import BanditRLProof.RL.OptimalTableRate

/-!
Agarwal et al., June 27, 2026, p. 27. Deterministic transfer for the planning part of Theorem 2.6.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ z : ℝ)

/-- Check a single direction with variance computed in the second model. -/
def directionalCheck (v : S → ℝ) : Prop :=
  ∀ x, |rowShift P H v x| ≤
    Real.sqrt (32 * rowVariance H v x * z) + 16 * (1-γ)⁻¹ * z
end

section
/-- Under the smallness condition the term proportional to the unknown error can be absorbed. -/
theorem absorb_transfer {B z D γ : ℝ} (hb : 1 ≤ B) (hz : 0 ≤ z)
    (hc : 256*z*B^2 ≤ 1) (hd : 0 ≤ D) (hlt : γ < 1)
    (h : D ≤ γ * (8*Real.sqrt z * Real.sqrt (2*B^3) +
       (8*Real.sqrt z*D + 16*B*z) * B)) :
    D ≤ 26 * Real.sqrt (B^3*z) := by
  have hb0 : 0 ≤ B := by linarith
  have he : 8*Real.sqrt z*B ≤ 1/2 := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by norm_num)
    rw [mul_pow,mul_pow,Real.sq_sqrt hz]
    linarith only [hc]
  have hl : 16*B*z*B ≤ Real.sqrt (B^3*z) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    have a : 256*z*B ≤ 1 := by
      apply le_trans _ hc
      exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    linarith only [mul_le_mul_of_nonneg_right a (show 0 ≤ B^3*z by positivity)]
  have hu : 8*Real.sqrt z*Real.sqrt (2*B^3) ≤ 12*Real.sqrt (B^3*z) := by
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hz,Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt (by positivity)]
    linarith only [show 0 ≤ B^3*z by positivity]
  have h' := h.trans (mul_le_of_le_one_left (by positivity) hlt.le)
  linarith only [h',hl,hu,mul_le_mul_of_nonneg_right he hd]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ z : ℝ)

omit [IsMarkovKernel P] [MeasurableSingletonClass A] [Fintype A] in
/-- Move the variance to the value of the same rule under the second model. -/
theorem check_recenter (u w : S → ℝ) {D : ℝ} (hd : 0 ≤ D) (hz : 0 ≤ z)
    (h : directionalCheck P H γ z u) (he : ∀ s, |u s-w s| ≤ D) (x : S × A) :
    |rowShift P H u x| ≤ 8*Real.sqrt z*Real.sqrt (rowVariance H w x) +
      (8*Real.sqrt z*D + 16*(1-γ)⁻¹*z) := by
  apply (h x).trans
  rw [← add_assoc]
  refine add_le_add ?_ le_rfl
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have hv := change_center H u w he x
  have hw : 0 ≤ rowVariance H w x := sub_nonneg.mpr (average_square (H x) w)
  have k := mul_le_mul_of_nonneg_right hv hz
  rw [add_sq, mul_pow (8 * Real.sqrt z) (Real.sqrt _),mul_pow (8 * Real.sqrt z) D,
    mul_pow,Real.sq_sqrt hz,Real.sq_sqrt hw]
  linarith only [k,show 0 ≤ 2*(8*Real.sqrt z*Real.sqrt (rowVariance H w x))*
    (8*Real.sqrt z*D) by positivity]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ z : ℝ)

/-- Evaluate one rule in two models by solving a scalar error inequality. -/
theorem cross_error (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (hz : 0 ≤ z) (hc : 256*z ≤ (1-γ)^2) (f : S → A)
    (h : directionalCheck P H γ z
      (stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ)) :
    ‖evalQ P r γ f - evalQ H r γ f‖ ≤ 26 * Real.sqrt ((1-γ)⁻¹ ^ 3*z) := by
  classical
  let π := Kernel.deterministic f (measurable_of_countable f)
  let v := stateValue P π r γ
  let w := stateValue H π r γ
  let u := fun y => Real.sqrt (rowVariance H w y)
  let D := ‖evalQ P r γ f - evalQ H r γ f‖
  let B := (1-γ)⁻¹
  have hd : 0 ≤ D := norm_nonneg _
  have hb : 1 ≤ B := (one_le_inv₀ (sub_pos.mpr hlt)).mpr (by linarith)
  have hb0 : 0 ≤ B := by linarith
  have hs : 256*z*B^2 ≤ 1 := by
    unfold B
    rw [inv_pow,← div_eq_mul_inv]
    exact (div_le_one (pow_pos (sub_pos.mpr hlt) 2)).mpr hc
  have he (s) : |v s - w s| ≤ D := by
    unfold v w π
    rw [deterministic_consistency P f hr hγ hlt,deterministic_consistency H f hr hγ hlt]
    simpa only [Pi.sub_apply,Real.norm_eq_abs,evalQ] using
      norm_le_pi_norm (evalQ P r γ f - evalQ H r γ f) (s,f s)
  have r' := check_recenter P H γ z v w hd hz h he
  have hw := (spread_results H π r γ hr hγ hlt).2.2.2.2
  rw [div_eq_mul_inv,← inv_pow] at hw
  have e : evalQ P r γ f - evalQ H r γ f = propagatedShift P H γ v f :=
    simulation P H r γ π hr hγ hlt
  apply absorb_transfer hb hz hs hd hlt
  change ‖evalQ P r γ f - evalQ H r γ f‖ ≤ _
  rw [e]
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ γ * (8*Real.sqrt z * Real.sqrt (2*B^3) +
       (8*Real.sqrt z*D + 16*B*z) * B))).mpr
  intro x
  rw [Real.norm_eq_abs]
  have ha : 0 ≤ 8*Real.sqrt z := by positivity
  exact (propagate_envelope P H hγ hlt f v u ha r' x).trans
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hw ha) le_rfl) hγ)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) (γ z : ℝ)

/-- Use a true optimizer for one direction and any empirical optimizer for the other. -/
theorem planning_bridge_results :
  Nonempty A → (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 →
  0 ≤ z → 256 * z ≤ (1-γ)^2 →
  directionalCheck P H γ z (topV P r γ) →
  directionalCheck H P γ z (topV H r γ) →
  ∀ g : S → A,
    stateValue H (Kernel.deterministic g (measurable_of_countable g)) r γ = topV H r γ →
    ‖evalQ P r γ g - topQ P r γ‖ ≤ 52 * Real.sqrt ((1-γ)⁻¹ ^ 3 * z) := by
  intro ha hr hγ hlt hz hc hp hh g hg
  letI : Nonempty A := ha
  obtain ⟨f,hf⟩ := optimal_rule P hr hγ hlt
  have a := cross_error P H r γ z hr hγ hlt hz hc f (by rw [hf]; exact hp)
  have b := cross_error H P r γ z hr hγ hlt hz hc g (by rw [hg]; exact hh)
  rw [optimal_pair P hr hγ hlt f hf] at a
  rw [optimal_pair H hr hγ hlt g hg] at b
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ 52 * Real.sqrt ((1-γ)⁻¹ ^ 3 * z))).mpr
  intro x
  have h₁ := (norm_le_pi_norm _ x).trans a
  have h₂ := (norm_le_pi_norm _ x).trans b
  simp only [Real.norm_eq_abs,Pi.sub_apply,abs_le] at h₁ h₂ ⊢
  constructor
  · linarith only [h₁.2,h₂.2,(policy_gap H hr hγ hlt f x).1]
  · exact (sub_nonpos.mpr (sub_nonneg.mp (policy_gap P hr hγ hlt g x).1)).trans
      (by positivity)
end

end BanditRLProof.DiscountedRL
