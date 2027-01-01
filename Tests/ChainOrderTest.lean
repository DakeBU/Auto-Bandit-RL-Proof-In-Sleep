import BanditRLProof.RL.ChainOrderTest
import Tests.ChainLogBudget
import Mathlib.Tactic

open Real
noncomputable section
namespace Tests.ChainOrderTestCanary

open BanditRLProof.PolicyGradient Tests.ChainLogBudgetCanary

theorem upper_log : Real.log (2*((4097:ℕ):ℝ)) ≤ 14 := by
  have he := Real.log_le_log (show 0 < 2*((4097:ℕ):ℝ) by norm_num)
    (show 2*((4097:ℕ):ℝ) ≤ (2:ℝ)^14 by norm_num)
  rw [Real.log_pow] at he
  norm_num at he ⊢
  linarith [log_two_upper]

theorem sixth_order : ((6:ℕ):ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1 := by
  apply (chain_threshold_log_test 4097 (by decide) 6).mpr
  have he := upper_log
  norm_num at he ⊢
  linarith

theorem lower_order (k : ℕ) (hk : k ≤ 6) :
    (k:ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1 :=
  le_trans (by exact_mod_cast hk) sixth_order

theorem zero_eligible :
    ((0:ℕ):ℝ) ≤ ((4097:ℕ):ℝ) / (40 * Real.log (2*((4097:ℕ):ℝ))) - 1 := lower_order 0 (by decide)

theorem nonquarter : ¬ 4 ∣ (4097:ℕ) := by decide

end Tests.ChainOrderTestCanary
