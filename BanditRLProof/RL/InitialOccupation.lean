import BanditRLProof.RL.MonteCarloReturn
import BanditRLProof.RL.PerformanceDifference
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Identify the objective under the mixed initial pair law and the normalized occupation of a pair with Chapter 1 planning quantities.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem initial_objective {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) :
    expected (transition P π) (choose π ∘ₘ μ) r γ = primalCost μ (stateValue P π r γ) := by
  rw [expected_eq_integral_actionValue P π hr hγ hlt,
    integral_after_kernel _ _ (table_integrable _ _)]
  have hs (s) : (∫ x, actionValue P π r γ x ∂choose π s) = stateValue P π r γ s :=
    (expected_eq_integral_actionValue P π hr hγ hlt (choose π s)).symm
  simp_rw [hs]
  simp only [integral_fintype (table_integrable _ _), smul_eq_mul, primalCost]

theorem discounted_pair {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    planMass P γ μ π x = (1-γ) * ∫ ω, pathReturn (({x} : Set (S × A)).indicator 1) γ ω ∂ν := by
  intro ν
  let b := ({x} : Set (S × A)).indicator (1 : S × A → ℝ)
  change _ = (1-γ) * expected (transition P π) (choose π ∘ₘ μ) b γ
  rw [initial_objective P π μ γ hγ hlt b (eventPay_bounds {x})]
  unfold planMass startMass primalCost
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end BanditRLProof.PolicyGradient
