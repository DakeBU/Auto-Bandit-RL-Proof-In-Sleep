import BanditRLProof.RL.ChainLogBudget
import Mathlib.Tactic

open Real
noncomputable section
namespace Tests.ChainLogBudgetCanary

open BanditRLProof.PolicyGradient

theorem log_two_lower : 1/2 ≤ Real.log 2 := chain_log_half 2 le_rfl

theorem log_three_lower : 1/2 ≤ Real.log 3 :=
  chain_log_half 3 (by norm_num)

theorem log_two_upper : Real.log 2 ≤ 1 := by
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)]

theorem no_small_order (k : ℕ) :
    ¬ (k:ℝ) ≤ ((1:ℕ):ℝ) / (40 * Real.log (2*((1:ℕ):ℝ))) - 1 := by
  intro hk
  have he := chain_order_product 1 le_rfl k hk
  norm_num at he
  nlinarith [log_two_lower,show (0:ℝ) ≤ k by positivity]

theorem zero_power : (((1:ℝ)+1)^2 / 3^1) * (4*((1:ℝ)+1)*(0:ℝ))^(0:ℕ) = 4/3 := by
  norm_num

end Tests.ChainLogBudgetCanary
