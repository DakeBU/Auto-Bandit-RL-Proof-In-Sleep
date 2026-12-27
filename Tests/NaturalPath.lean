import BanditRLProof.RL.NaturalPath
import Tests.NaturalRowBudget
import Tests.NaturalBudgetDrop
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalPathCanary

open BanditRLProof.PolicyGradient Tests.NaturalRowBudgetCanary Tests.NaturalBudgetDropCanary

abbrev ratePath := naturalIterate rateChain rateStart (1/2) lockedPay 1

theorem time_zero : ratePath 0 = blankScore :=
  natural_iterate_zero rateChain rateStart (1/2) lockedPay 1

theorem no_law_needed :
    naturalIterate rateChain 0 2 lockedPay (-1) 0 = blankScore :=
  natural_iterate_zero rateChain 0 _ _ _

theorem time_one : ratePath 1 = rateStep blankScore :=
  natural_iterate_succ rateChain rateStart (1/2) lockedPay 1 0

theorem time_two : ratePath 2 = rateStep (rateStep blankScore) :=
  natural_iterate_succ rateChain rateStart (1/2) lockedPay 1 1

theorem any_rounds (t : ℕ) : rateValue (ratePath 0) ≤ rateValue (ratePath t) :=
  natural_return_mono rateChain rateStart _ (by norm_num) (by norm_num)
    _ locked_pay_range _ zero_lt_one (Nat.zero_le t)

theorem time_zero_signed (g f : ℕ → ℝ) (hg : Antitone g)
    (hd : ∀ t, g t ≤ f t - f (t+1)) :
    ((0:ℕ) : ℝ) * g 0 ≤ f 0 - f 0 :=
  last_gap_budget g f hg hd 0

theorem negative_comparison (T : ℕ) :
    (T : ℝ) * (-1) ≤ 0 - (T : ℝ) := by
  have h := last_gap_budget (fun _ => -1) (fun t => (t : ℝ))
    (fun _ _ _ => le_rfl) (fun t => by push_cast; linarith) T
  simpa only [Nat.cast_zero] using h

theorem rewarded_return :
    rateValue (naturalIterate rateChain rateStart (1/2) lockedPay (Real.log 2) 1) = 8/5 := by
  have he := natural_policy_supported rateChain rateStart (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range (Real.log 2) blankScore true rate_mass true
  change _ = softmaxProbability (0 : Bool → ℝ) true *
    Real.exp (Real.log 2 / (1-1/2) * lockedAdv rateChain true true) /
      rowPartition 0 (lockedAdv rateChain true) (Real.log 2 / (1-1/2)) at he
  rw [locked_partition rateChain rateChain_apply, locked_advantage rateChain rateChain_apply] at he
  have h : Real.log 2 / (1-1/2) * (1/2) = Real.log 2 := by ring
  simp only [if_true,h,Real.exp_log (show (0:ℝ) < 2 by norm_num)] at he
  rw [rateValue,rateStart,locked_return rateChain rateChain_apply]
  change 2 * softmaxProbability (naturalStep rateChain rateStart (1/2) lockedPay
    (Real.log 2) blankScore true) true = _
  rw [he]
  norm_num [softmaxProbability,softmaxDenominator]

end Tests.NaturalPathCanary
