import BanditRLProof.RL.ScalarHistory
import Tests.ScalarPast
import Tests.ScalarPathCost
import Mathlib.Tactic

open MeasureTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarHistoryCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarPastCanary Tests.ScalarPathCostCanary

def payout (i : ℕ) (_ : ℝ) : ℝ := if i = 0 then -3/4 else 1/4

theorem bounded_pay (i : ℕ) (ω : ℝ) : |payout i ω| ≤ 1 := by
  unfold payout
  split_ifs <;> norm_num

theorem pay_cond (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ) (hi : i < 2) :
    μ[payout i | Real.measurableSpace] =ᵐ[μ] fun ω =>
       (1/4)*scalarAction (-3) (-3) 1 (1/2) (beforeSum (1/2) payout i ω) := by
  rw [condExp_of_stronglyMeasurable le_rfl (show StronglyMeasurable (payout i)
    from stronglyMeasurable_const) (integrable_const _)]
  exact Eventually.of_forall fun ω => by
    interval_cases i <;> norm_num [payout,scalarAction,beforeSum,rawBalance,stoppedAdd]

theorem weighted_pay (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    observedMean μ (1/4) (-3) (-3) 1 (1/2) (beforeSum (1/2) payout 1) (payout 1) := by
  exact history_test μ (G := Real.measurableSpace) le_rfl _ _ _ _ _ payout 1
    (fun _ _ => measurable_const) (integrable_const _) (pay_cond μ 1 (by norm_num))

theorem upper_pay (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (∫ ω, pathRegret (1/4) (-3) (-3) 1 (1/2) 1 payout 2 ω ∂μ) ≤
      2*(1/2+1)+(2:ℕ)*(2*|(1/4)*(-3:ℝ)| * Real.exp (-|(1/4)*(-3:ℝ)| * (1/2))) := by
  refine history_cost μ _ _ _ _ _ _ 2 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    payout (fun _ => measurable_const)
    (fun i _ => Eventually.of_forall (bounded_pay i)) ?_
  exact fun i hi => ⟨Real.measurableSpace,le_rfl,fun _ _ => measurable_const,pay_cond μ i hi⟩

end Tests.ScalarHistoryCanary
