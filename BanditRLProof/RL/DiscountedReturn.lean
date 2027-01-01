import BanditRLProof.RL.DiscountedPath

/-!
Realized and expected discounted returns. The bounded geometric envelope makes the sum and integral commute, before the one-step recursion is derived.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {X : Type*} {r : X → ℝ} {γ : ℝ}

/-- The realized discounted return on the whole sample path. -/
def pathReturn (r : X → ℝ) (γ : ℝ) (ω : ℕ → X) : ℝ := ∑' n : ℕ, γ ^ n * r (ω n)

theorem discounted_term_bound (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ)
    (ω : ℕ → X) (n : ℕ) : ‖γ ^ n * r (ω n)‖ ≤ γ ^ n := by
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hγ n) (hr _).1)]
  exact mul_le_of_le_one_right (pow_nonneg hγ n) (hr _).2

theorem pathReturn_summable (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ω : ℕ → X) : Summable (fun n : ℕ => γ ^ n * r (ω n)) :=
  (summable_geometric_of_lt_one hγ hlt).of_norm_bounded (discounted_term_bound hr hγ ω)

theorem pathReturn_bounds (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ω : ℕ → X) : pathReturn r γ ω ∈ Set.Icc 0 ((1 - γ)⁻¹) := by
  refine ⟨tsum_nonneg fun n => mul_nonneg (pow_nonneg hγ n) (hr _).1, ?_⟩
  rw [← tsum_geometric_of_lt_one hγ hlt]
  exact (pathReturn_summable hr hγ hlt ω).tsum_le_tsum
    (fun n => le_trans (le_abs_self _) (discounted_term_bound hr hγ ω n))
    (summable_geometric_of_lt_one hγ hlt)

variable [MeasurableSpace X]

theorem pathReturn_integrable (hrm : Measurable r) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν] :
    Integrable (pathReturn r γ) ν := by
  have hm : Measurable (pathReturn r γ) := by
    apply measurable_of_tendsto_metrizable
      (f := fun N (ω : ℕ → X) => ∑ n ∈ Finset.range N, γ ^ n * r (ω n))
    · intro N
      exact Finset.measurable_sum _ fun i _ => measurable_const.mul (hrm.comp (measurable_pi_apply i))
    · exact tendsto_pi_nhds.mpr fun ω => (pathReturn_summable hr hγ hlt ω).hasSum.tendsto_sum_nat
  apply Integrable.of_bound hm.aestronglyMeasurable ((1 - γ)⁻¹)
  filter_upwards with ω
  rw [Real.norm_of_nonneg (pathReturn_bounds hr hγ hlt ω).1]
  exact (pathReturn_bounds hr hγ hlt ω).2

variable (K : Kernel X X) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]

def expected (r : X → ℝ) (γ : ℝ) : ℝ :=
  ∫ ω, pathReturn r γ ω ∂(paths K μ)

theorem expected_hasSum (hrm : Measurable r) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    HasSum (fun n : ℕ => γ ^ n * ∫ x, r x ∂(marginal K μ n)) (expected K μ r γ) := by
  let F (n : ℕ) (ω : ℕ → X) := γ ^ n * r (ω n)
  have hi (n : ℕ) : Integrable (F n) (paths K μ) :=
    Integrable.of_bound (measurable_const.mul (hrm.comp (measurable_pi_apply n))).aestronglyMeasurable
      (γ ^ n) (Filter.Eventually.of_forall fun ω => discounted_term_bound hr hγ ω n)
  have hs : Summable (fun n => ∫ ω, ‖F n ω‖ ∂(paths K μ)) := by
    refine (summable_geometric_of_lt_one hγ hlt).of_norm_bounded fun n => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    have h := integral_mono (hi n).norm (integrable_const (γ ^ n))
      (fun ω => discounted_term_bound hr hγ ω n)
    simpa using h
  have h := hasSum_integral_of_summable_integral_norm hi hs
  have hm (n : ℕ) : (∫ x, r x ∂(marginal K μ n)) = ∫ ω, r (ω n) ∂(paths K μ) :=
    integral_map (measurable_pi_apply n).aemeasurable hrm.aestronglyMeasurable
  simpa only [hm, F, integral_const_mul, expected, pathReturn] using h

theorem expected_step (hrm : Measurable r) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    expected K μ r γ = (∫ x, r x ∂μ) + γ * expected K (K ∘ₘ μ) r γ := by
  have hs := expected_hasSum K μ hrm hr hγ hlt
  have ht := expected_hasSum K (K ∘ₘ μ) hrm hr hγ hlt
  rw [← hs.tsum_eq, hs.summable.tsum_eq_zero_add, marginal_zero, pow_zero, one_mul,
      ← ht.tsum_eq, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  rw [marginal_shift, pow_succ', mul_assoc]

end BanditRLProof.DiscountedRL
