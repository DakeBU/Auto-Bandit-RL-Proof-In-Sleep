import BanditRLProof.RL.ScalarPathCost
import Tests.ScalarPast
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarPathCostCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarPastCanary

def signal (i : ℕ) (_ : ℝ) : ℝ := if i = 0 then -3/4 else 1/4

theorem positive_two (ω : ℝ) : pathRegret (1/4) (-3) (-3) 1 (1/2) 1 signal 2 ω = 1 := by
  norm_num [pathRegret,Finset.sum_range_succ,beforeSum,rawBalance,stoppedAdd,signal,scalarAction]

theorem no_rounds (r : ℕ → ℝ → ℝ) (ω : ℝ) :
    pathRegret 13 2 0 1 (-1) 3 r 0 ω = 0 := by
  simp [pathRegret]

theorem one_round (r : ℕ → ℝ → ℝ) (ω : ℝ) :
    pathRegret 2 1 (-1) 1 1 (-1) r 1 ω = -4 := by
  rw [path_cost_sum]
  norm_num [comparatorCost,scalarAction,beforeSum,rawBalance]

theorem mean_two (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ ω, pathRegret (1/4) (-3) (-3) 1 (1/2) 1 signal 2 ω ∂μ) = 1 := by
  simp_rw [positive_two]
  simp

theorem path_on_signal (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (pathRegret (1/4) (-3) (-3) 1 (1/2) 1 signal 2) μ :=
  path_integrable μ _ _ _ _ _ _ _ (fun _ => measurable_const) _

theorem two_summands (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∑ i ∈ Finset.range 2, ∫ ω,
      comparatorCost (1/4) (-3) (-3) 1 (1/2) 1 signal i ω ∂μ) = 1 := by
  rw [← path_integral μ _ _ _ _ _ _ signal (fun _ => measurable_const) 2]
  exact mean_two μ

end Tests.ScalarPathCostCanary
