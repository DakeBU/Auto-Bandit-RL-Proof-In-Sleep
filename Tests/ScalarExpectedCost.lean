import BanditRLProof.RL.ScalarExpectedCost
import Tests.ScalarDrift
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.ScalarExpectedCostCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarDriftCanary

def rawResponses (b : ℝ) : ℕ → ℝ
  | 0 => -3/4
  | i+1 => (1/4)*scalarAction (-3) (-3) 1 b
      (rawBalance b (fun _ => -3/4) (i+1))

theorem first_switch {Ω : Type*} (ω : Ω) :
    beforeSum (1/2) (fun t _ => rawResponses (1/2) t) 1 ω = -3/4 := by
  norm_num [beforeSum,rawBalance,stoppedAdd,rawResponses]

theorem positive_cost {Ω : Type*} (ω : Ω) :
    comparatorCost (1/4) (-3) (-3) 1 (1/2) 1 (fun t _ => rawResponses (1/2) t) 0 ω = 1 := by
  norm_num [comparatorCost,beforeSum,rawBalance,scalarAction]

theorem right_choice {Ω : Type*} (ω : Ω) :
    comparatorCost (1/4) (-3) (-3) 1 (1/2) 1 (fun t _ => rawResponses (1/2) t) 1 ω = 0 := by
  unfold comparatorCost
  rw [first_switch]
  norm_num [scalarAction]

theorem realized_pair {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    (∑ i ∈ Finset.range 2, ∫ ω, comparatorCost (1/4) (-3) (-3) 1 (1/2) 1
      (fun t _ => rawResponses (1/2) t) i ω ∂μ) ≤
      2*((1/2:ℝ)+1)+(↑(2:ℕ):ℝ)*(2*|(1/4:ℝ)*(-3)| * Real.exp (-|(1/4:ℝ)*(-3)| * (1/2))) := by
  refine scalar_expected_cost μ _ _ _ _ _ _ 2 (by norm_num) le_rfl (by norm_num)
    le_rfl (by norm_num) (by norm_num) (by norm_num) _ (fun i => measurable_const) ?_ ?_
  · intro i hi
    interval_cases i <;> norm_num [rawResponses,scalarAction,rawBalance,stoppedAdd]
  · intro i hi f hf _
    interval_cases i <;>
      norm_num [rawResponses,beforeSum,rawBalance,stoppedAdd,scalarAction]

end Tests.ScalarExpectedCostCanary
