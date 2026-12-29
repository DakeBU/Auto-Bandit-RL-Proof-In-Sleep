import BanditRLProof.RL.NaturalRowBudget
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalRowBudgetCanary

open BanditRLProof.PolicyGradient

abbrev rateChain : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)
abbrev ratePolicy : Kernel Bool Bool :=
  Kernel.deterministic (fun _ => true) (measurable_of_countable _)
abbrev rateStart := Measure.dirac true
abbrev blankScore : Bool → Bool → ℝ := 0
abbrev rateValue (z : Bool → Bool → ℝ) := logitReturn rateChain rateStart (1/2) lockedPay z

theorem rateChain_apply (x : Bool × Bool) : rateChain x = Measure.dirac x.1 := by
  rw [rateChain,Kernel.deterministic_apply]

theorem rate_mass : 0 < policyVisits rateChain rateStart (1/2) blankScore true := by
  letI := softmax_table_markov blankScore
  exact visit_positive rateChain _ _ _ (by norm_num) (by norm_num) true (by simp [rateStart,measureReal_def])

theorem row_nonnegative (z : Bool → Bool → ℝ) :
    0 ≤ actionBudget rateChain (1/2) lockedPay 1 ratePolicy z false :=
  action_budget_nonneg rateChain _ (by norm_num) (by norm_num) _ locked_pay_range
    _ zero_lt_one ratePolicy _ _

theorem deterministic_divergence (s : Bool) :
    actionKL (fun a => (ratePolicy s).real {a}) 0 = Real.log 2 := by
  rw [actionKL_initial_identity _ (fun _ => measureReal_nonneg)
    (by simp [ratePolicy,Kernel.deterministic_apply,measureReal_def])]
  simp [ratePolicy,Kernel.deterministic_apply,measureReal_def]

theorem attain_initial :
    actionBudget rateChain (1/2) lockedPay 1 ratePolicy 0 false = Real.log 2 + 4 := by
  letI := softmax_table_markov blankScore
  unfold actionBudget
  rw [locked_state_value rateChain rateChain_apply]
  change actionKL (fun a => (ratePolicy false).real {a}) 0 / 1 + _ = _
  rw [deterministic_divergence]
  norm_num

theorem initial_discount_zero :
    actionBudget rateChain 0 lockedPay 2 ratePolicy 0 true ≤ Real.log 2 / 2 + 1 := by
  simpa using action_budget_initial rateChain 0 le_rfl zero_lt_one _ locked_pay_range
    2 (by norm_num) ratePolicy true

theorem row_at_training :
    letI := softmax_table_markov blankScore
    (∑ a, (ratePolicy true).real {a} * advantage rateChain lockedPay (1/2)
      (softmaxTable blankScore) (true,a)) / (1-1/2) ≤
      actionBudget rateChain (1/2) lockedPay 1 ratePolicy 0 true -
        actionBudget rateChain (1/2) lockedPay 1 ratePolicy
          (naturalStep rateChain rateStart (1/2) lockedPay 1 blankScore) true :=
  natural_comparator_row rateChain rateStart _ (by norm_num) (by norm_num)
    _ locked_pay_range _ zero_lt_one _ _ _ rate_mass

end Tests.NaturalRowBudgetCanary
