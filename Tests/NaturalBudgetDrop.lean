import BanditRLProof.RL.NaturalBudgetDrop
import Tests.NaturalRowBudget
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalBudgetDropCanary

open BanditRLProof.PolicyGradient Tests.NaturalRowBudgetCanary

abbrev rateB := comparatorBudget rateChain rateStart (1/2) lockedPay 1 ratePolicy
abbrev rateStep := naturalStep rateChain rateStart (1/2) lockedPay 1
abbrev rateTarget := primalCost rateStart (stateValue rateChain ratePolicy lockedPay (1/2))

theorem zero_comparator_weight :
    visits (planMass rateChain (1/2) (Measure.dirac false) ratePolicy) true = 0 := by
  have hm : 0 ≤ visits (planMass rateChain (1/2) (Measure.dirac false) ratePolicy) true :=
    sum_nonneg fun a _ => (average_flow rateChain ratePolicy
      (by norm_num) (by norm_num) (Measure.dirac false)).1.1 (true,a)
  by_contra hn
  have h := comparator_visits_supported rateChain (Measure.dirac false) (1/2)
    (by norm_num) (by norm_num) blankScore ratePolicy true (lt_of_le_of_ne hm (Ne.symm hn))
  exact (ne_of_gt h) (locked_missing_state rateChain rateChain_apply)

theorem weighted_nonnegative (z : Bool → Bool → ℝ) : 0 ≤ rateB z :=
  (comparator_budget_bounds rateChain rateStart _ (by norm_num) (by norm_num)
    _ locked_pay_range _ zero_lt_one ratePolicy z).1

theorem weighted_upper : rateB blankScore ≤ Real.log 2 + 4 := by
  have h := (comparator_budget_bounds rateChain rateStart (1/2) (by norm_num) (by norm_num)
    _ locked_pay_range _ zero_lt_one ratePolicy blankScore).2
  norm_num at h
  exact h

theorem actual_budget_drop (z : Bool → Bool → ℝ) :
    rateTarget - rateValue z ≤ rateB z - rateB (rateStep z) :=
  natural_budget_drop rateChain rateStart _ (by norm_num) (by norm_num)
    _ locked_pay_range _ zero_lt_one ratePolicy z

theorem target_two : rateTarget = 2 := by
  rw [rateTarget,rateStart,start_at_point,locked_state_value rateChain rateChain_apply]
  simp [ratePolicy,Kernel.deterministic_apply,measureReal_def]

theorem one_unit_drop : 1 ≤ rateB blankScore - rateB (rateStep blankScore) := by
  have h := actual_budget_drop blankScore
  rw [target_two,rateValue,rateStart,locked_return rateChain rateChain_apply] at h
  norm_num [blankScore,softmaxProbability,softmaxDenominator] at h
  exact h

end Tests.NaturalBudgetDropCanary
