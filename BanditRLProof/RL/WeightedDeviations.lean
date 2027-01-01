import BanditRLProof.RL.ReturnVariance
import BanditRLProof.RL.FiniteStationary
import BanditRLProof.RL.DiscountedComparison

/-!
Agarwal et al., June 27, 2026, pp. 29–30. Weighted deviations for stationary policies.
-/

open Matrix MeasureTheory ProbabilityTheory Preorder
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    {r : S × A → ℝ} {γ : ℝ}

theorem tail_range (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) :
    tailSpread P π r γ x ∈ Set.Icc 0 ((1-γ)⁻¹ ^ 2) := by
  let ν := paths (transition P π) (transition P π x)
  let m := ∫ s, stateValue P π r γ s ∂P x
  let B := (1-γ)⁻¹
  have hv (s) : stateValue P π r γ s ∈ Set.Icc 0 B := by
    rw [(stationary_consistency P π hr hγ hlt).1]
    refine ⟨integral_nonneg fun a => (actionValue_bounds P π hr hγ hlt (s,a)).1,?_⟩
    simpa using integral_mono (table_integrable (fun a => actionValue P π r γ (s,a)) (π s))
      (integrable_const B) (fun a => (actionValue_bounds P π hr hγ hlt (s,a)).2)
  have hm : m ∈ Set.Icc 0 B := by
    refine ⟨integral_nonneg fun s => (hv s).1,?_⟩
    simpa [m] using integral_mono (table_integrable (stateValue P π r γ) (P x))
      (integrable_const B) (fun s => (hv s).2)
  have h (ω) : (pathReturn r γ ω - m)^2 ≤ B^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    have hb : pathReturn r γ ω ∈ Set.Icc 0 B := pathReturn_bounds hr hγ hlt ω
    exact abs_le.mpr ⟨by linarith only [hm.2,hb.1],by linarith only [hm.1,hb.2]⟩
  refine ⟨integral_nonneg fun _ => sq_nonneg _,?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (return_square hr hγ hlt ν m) (integrable_const (B^2)) h

/-- Discard only the nonnegative conditional action variance. -/
theorem tail_lower (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) :
    rowVariance P (stateValue P π r γ) x +
      γ^2 * (∫ y, tailSpread P π r γ y ∂transition P π x) ≤ tailSpread P π r γ x := by
  rw [tail_decomposition P π hr hγ hlt]
  simp_rw [tail_factor P π hr hγ hlt]
  rw [integral_const_mul]
  exact le_add_of_nonneg_right (integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
end

section
variable {X : Type*} [MeasurableSpace X] [Fintype X] [MeasurableSingletonClass X]

theorem average_square (ν : Measure X) [IsProbabilityMeasure ν] (w : X → ℝ) :
    (∫ y, w y ∂ν)^2 ≤ ∫ y, (w y)^2 ∂ν := by
  let m := ∫ y, w y ∂ν
  have h : 0 ≤ ∫ y, (w y - m)^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  rw [centered_second ν w (table_integrable _ _) (table_integrable _ _) m] at h
  unfold m at h
  linarith only [h]

/-- Compare the scaled square with a constant plus the discounted tail variance. -/
theorem weighted_square (K : Kernel X X) [IsMarkovKernel K] {γ : ℝ}
    (hγ : 0 ≤ γ) (hlt : γ < 1) (v U w : X → ℝ)
    (hv : ∀ x, 0 ≤ v x) (hb : ∀ x, U x ≤ (1-γ)⁻¹ ^ 2)
    (hu : ∀ x, v x + γ^2 * (∫ y, U y ∂K x) ≤ U x)
    (hw : ∀ x, w x = Real.sqrt (v x) + γ * ∫ y, w y ∂K x) :
    ‖w‖ ≤ Real.sqrt (2 / (1-γ)^3) := by
  let B := (1-γ)⁻¹ ^ 2
  let p := fun x => (1-γ) * (w x)^2
  let q := fun x => B + γ * U x
  have hd := sub_pos.mpr hlt
  have hp (x) : p x ≤ v x + γ * ∫ y, p y ∂K x := by
    unfold p
    rw [hw x,integral_const_mul]
    have e := mul_le_mul_of_nonneg_left (average_square (K x) w) (mul_nonneg hγ hd.le)
    have c := mul_nonneg hγ (sq_nonneg
      (Real.sqrt (v x) - (1-γ)*(∫ y, w y ∂K x)))
    linarith only [e,c,Real.sq_sqrt (hv x)]
  have hq (x) : v x + γ * (∫ y, q y ∂K x) ≤ q x := by
    unfold q
    rw [integral_add (integrable_const _) (table_integrable _ _),integral_const,
      probReal_univ,one_smul,integral_const_mul]
    have e : 0 ≤ (1-γ)*(B-U x) := mul_nonneg hd.le (sub_nonneg.mpr (hb x))
    linarith only [e,hu x]
  have hc (x) : p x - q x ≤ ‖p-q‖ := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      (le_abs_self (p x-q x)).trans (norm_le_pi_norm (p-q) x)
  have h := discounted_compare K (r := v) hγ hlt p q (fun _ => table_integrable _ _)
    (fun _ => table_integrable _ _) _ hc hp hq
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
  intro x
  rw [Real.norm_eq_abs]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,← mul_le_mul_iff_right₀ hd]
  refine le_trans (h x) ?_
  have hh : (1-γ)*(2/(1-γ)^3) = 2*B := by unfold B; field_simp
  rw [hh]
  have hb' : U x ≤ B := hb x
  have hb0 : 0 ≤ B := sq_nonneg _
  unfold q
  linarith only [mul_le_mul_of_nonneg_left hb' hγ,mul_le_of_le_one_left hb0 hlt.le]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (r : S × A → ℝ) (γ : ℝ)

/-- Lemma 2.12 and the preceding return variance bound, including zero discount. -/
theorem spread_results :
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 →
  (∀ x, tailSpread P π r γ x ∈ Set.Icc 0 ((1-γ)⁻¹ ^ 2)) ∧
  (∀ x, returnVariance P π r γ x = γ^2 * tailSpread P π r γ x) ∧
  (∀ x, rowVariance P (stateValue P π r γ) x +
    γ^2 * (∫ y, tailSpread P π r γ y ∂transition P π x) ≤ tailSpread P π r γ x) ∧
  ‖returnVariance P π r γ‖ ≤ γ^2 / (1-γ)^2 ∧
  ‖(1 - γ • policyMatrix P π)⁻¹ *ᵥ
    (fun x => Real.sqrt (rowVariance P (stateValue P π r γ) x))‖ ≤ Real.sqrt (2 / (1-γ)^3) := by
  intro hr hγ hlt
  have hb := tail_range P π hr hγ hlt
  have he := tail_factor P π hr hγ hlt
  have hu := tail_lower P π hr hγ hlt
  refine ⟨hb,he,hu,?_,?_⟩
  · apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ γ^2 / (1-γ)^2)).2
    intro x
    rw [he,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hb x).1),div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (hb x).2 (sq_nonneg _)
  · let v := rowVariance P (stateValue P π r γ)
    let z := fun x => Real.sqrt (v x)
    let w := (1 - γ • policyMatrix P π)⁻¹ *ᵥ z
    have hv (x) : 0 ≤ v x := sub_nonneg.mpr (average_square (P x) _)
    refine weighted_square (transition P π) hγ hlt v (tailSpread P π r γ)
      w hv (fun x => (hb x).2) hu ?_
    intro x
    have h := (fixedPoint_iff_resolvent (policyMatrix_stochastic P π) hγ hlt z w).mpr rfl
    have h' := congrFun h x
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,policyMatrix_action] at h'
    rw [transition_average]
    exact h'
end

end BanditRLProof.DiscountedRL
