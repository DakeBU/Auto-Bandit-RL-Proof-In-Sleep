import BanditRLProof.RL.NaturalAccuracy
import Tests.NaturalRowBudget
import Tests.NaturalBudgetDrop
import Tests.NaturalPath
import Tests.NaturalRate
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalAccuracyCanary

open BanditRLProof.PolicyGradient Tests.NaturalRowBudgetCanary Tests.NaturalBudgetDropCanary Tests.NaturalPathCanary Tests.NaturalRateCanary

theorem unit_is_large :
    (1-1/2 : ℝ)^2 * Real.log (Fintype.card Bool : ℝ) ≤ 1 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
  norm_num
  linarith only [h]

theorem large_at_equality (η : ℝ) (hη : 0 < η)
    (he : η = (1-1/2)^2 * Real.log (Fintype.card Bool : ℝ)) (T : ℕ) (hT : 1 ≤ T) :
    rateOpt - 2 / ((1-1/2)^2 * T) ≤
      rateValue (naturalIterate rateChain rateStart (1/2) lockedPay η T) :=
  natural_large_step rateChain rateStart _ (by norm_num) (by norm_num) _ locked_pay_range
    η hη he.ge _ hT

theorem exact_threshold :
    rateOpt - 1 ≤ rateValue (ratePath 8) :=
  natural_tolerance rateChain rateStart _ (by norm_num) (by norm_num) _ locked_pay_range
    _ zero_lt_one unit_is_large 1 zero_lt_one 8 (by norm_num)

theorem just_above_integer :
    (5:ℝ) < 2 / ((1-1/2)^2 * (3/2)) ∧ 2 / ((1-1/2)^2 * (3/2)) ≤ (6:ℝ) := by
  norm_num

theorem rounded_choice :
    ⌈(2 : ℝ) / ((1-1/2)^2 * (3/2))⌉₊ = 6 := by
  rw [Nat.ceil_eq_iff (by norm_num : (6:ℕ) ≠ 0)]
  norm_num

theorem rounded_return :
    rateOpt - 3/2 ≤ rateValue (ratePath 6) := by
  have h := natural_ceiling rateChain rateStart (1/2) (by norm_num) (by norm_num)
    _ locked_pay_range _ zero_lt_one unit_is_large (3/2) (by norm_num)
  rw [rounded_choice] at h
  exact h

theorem larger_count :
    rateOpt - 3/2 ≤ rateValue (ratePath 9) :=
  natural_tolerance rateChain rateStart _ (by norm_num) (by norm_num) _ locked_pay_range
    _ zero_lt_one unit_is_large (3/2) (by norm_num) 9 (by norm_num)

end Tests.NaturalAccuracyCanary
