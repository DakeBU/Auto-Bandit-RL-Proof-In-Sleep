import BanditRLProof.RL.DiscountedComparison
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Define the return starting at the current reward. The pathwise split and geometric bounds apply before specifying the path law.
-/

open MeasureTheory ProbabilityTheory Preorder Filter
open MeasureTheory.Filtration
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

def futurePay {X : Type*} (r : X → ℝ) (γ : ℝ) (t : ℕ) (ω : ℕ → X) : ℝ :=
  pathReturn r γ (fun i => ω (t + i))

theorem future_step {X : Type*} (r : X → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (t : ℕ) (ω : ℕ → X) :
    futurePay r γ t ω = r (ω t) + γ * futurePay r γ (t + 1) ω := by
  unfold futurePay pathReturn
  rw [(pathReturn_summable hr hγ hlt (fun i => ω (t + i))).tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_zero, one_mul, ← tsum_mul_left, pow_succ', mul_assoc]
  congr 1
  apply tsum_congr
  intro i
  rw [show t + (i + 1) = t + 1 + i by omega]

theorem split_return {X : Type*} (r : X → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (t : ℕ) (ω : ℕ → X) :
    pathReturn r γ ω = (∑ i ∈ Finset.range t, γ ^ i * r (ω i)) + γ ^ t * futurePay r γ t ω := by
  induction t with
  | zero => simp [futurePay, pathReturn]
  | succ t ih =>
    rw [ih, Finset.sum_range_succ, future_step r γ hr hγ hlt t ω, pow_succ]
    ring

theorem future_control {X : Type*} [MeasurableSpace X] (r : X → ℝ) (γ : ℝ)
    (hm : Measurable r) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ν : Measure (ℕ → X)) [IsProbabilityMeasure ν] (t : ℕ) :
    Measurable (futurePay r γ t) ∧ (∀ ω, futurePay r γ t ω ∈ Set.Icc 0 ((1 - γ)⁻¹)) ∧
      Integrable (futurePay r γ t) ν := by
  have m : Measurable (futurePay r γ t) := by
    apply measurable_of_tendsto_metrizable
      (f := fun N (ω : ℕ → X) => ∑ i ∈ Finset.range N, γ ^ i * r (ω (t + i)))
    · intro N
      exact Finset.measurable_sum _ fun i _ =>
        measurable_const.mul (hm.comp (measurable_pi_apply _))
    · exact tendsto_pi_nhds.mpr fun ω =>
        (pathReturn_summable hr hγ hlt (fun i => ω (t + i))).hasSum.tendsto_sum_nat
  have b : ∀ ω, futurePay r γ t ω ∈ Set.Icc 0 ((1 - γ)⁻¹) :=
    fun ω => pathReturn_bounds hr hγ hlt (fun i => ω (t + i))
  refine ⟨m, b, Integrable.of_bound m.aestronglyMeasurable ((1 - γ)⁻¹) ?_⟩
  filter_upwards with ω
  rw [Real.norm_of_nonneg (b ω).1]
  exact (b ω).2

end BanditRLProof.PolicyGradient
