import BanditRLProof.RL.NaturalRate
import Tests.NaturalRowBudget
import Tests.NaturalBudgetDrop
import Tests.NaturalPath
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalRateCanary

open BanditRLProof.PolicyGradient Tests.NaturalRowBudgetCanary Tests.NaturalBudgetDropCanary Tests.NaturalPathCanary

abbrev rateOpt := primalCost rateStart (topV rateChain lockedPay (1/2))

theorem deterministic_comparison (T : ℕ) (hT : 1 ≤ T) :
    2 - rateValue (ratePath T) ≤ Real.log 2 / T + 4 / T := by
  have h := natural_comparator_rate rateChain rateStart (1/2) (by norm_num)
    (by norm_num) _ locked_pay_range _ zero_lt_one ratePolicy T hT
  change rateTarget - rateValue (ratePath T) ≤ _ at h
  rw [target_two] at h
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

theorem one_iteration :
    rateOpt - Real.log 2 - 4 ≤ rateValue (ratePath 1) := by
  have h := theorem_10_8 rateChain rateStart (1/2) (by norm_num)
    (by norm_num) _ locked_pay_range _ zero_lt_one 1 le_rfl
  norm_num [rateOpt,rateValue,ratePath] at h ⊢
  exact h

theorem zero_discount_final (T : ℕ) (hT : 1 ≤ T) :
    primalCost rateStart (topV rateChain lockedPay 0) - Real.log 2 / T - 1 / T ≤
      logitReturn rateChain rateStart 0 lockedPay (naturalIterate rateChain rateStart 0 lockedPay 1 T) := by
  simpa using theorem_10_8 rateChain rateStart 0 le_rfl zero_lt_one
    _ locked_pay_range _ zero_lt_one T hT

abbrev singleAct : Kernel (Bool × Unit) Bool :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)
abbrev noPay : Bool × Unit → ℝ := fun _ => 0

theorem no_entropy_cost (η : ℝ) (hη : 0 < η) (T : ℕ) (hT : 1 ≤ T) :
    primalCost rateStart (topV singleAct noPay 0) - 1 / T ≤
      logitReturn singleAct rateStart 0 noPay (naturalIterate singleAct rateStart 0 noPay η T) := by
  simpa using theorem_10_8 singleAct rateStart 0 le_rfl zero_lt_one
    noPay (fun _ => ⟨le_rfl,zero_le_one⟩) η hη T hT

end Tests.NaturalRateCanary
