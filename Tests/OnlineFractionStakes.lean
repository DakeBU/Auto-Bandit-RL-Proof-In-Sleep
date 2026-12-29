import BanditRLProof.OnlineFractionStakes
import Tests.OnlineScaledCoin
import Tests.OnlineFairBank
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace Tests.OnlineFractionStakesCanary

open BanditRL.OnlineLower Tests.OnlineScaledCoinCanary Tests.OnlineFairBankCanary

def halfBank : Bettor := fun _ _ _ => 1/2

theorem all_in_at_two (c : ℕ → ℝ) (hc : c 0 = 2) :
    stake (fractionStakes halfBank) 1 c 1 = 1 := by
  rw [fraction_stakes_at _ _ (by norm_num)]
  norm_num [halfBank, hc]

theorem zero_after_loss (c : ℕ → ℝ) (hc : c 0 = -2) (n : ℕ) :
    betBank (fractionStakes halfBank) 1 c (n+1) = 0 := by
  rw [fraction_bank_product _ _ (by norm_num)]
  have h : (∏ t ∈ range (n+1), (1 + c t * halfBank 1 t (fun j => c j.val))) = 0 :=
    prod_eq_zero (mem_range.mpr (Nat.zero_lt_succ n)) (by norm_num [halfBank,hc])
  rw [h, mul_zero]

theorem double_twice : betBank (fractionStakes halfBank) 1 (fun _ => 2) 2 = 4 := by
  rw [fraction_bank_product _ _ (by norm_num)]
  norm_num [halfBank, prod_range_succ]

theorem permissible_all_in (c : ℕ → ℝ) (T : ℕ) (hc : ∀ t < T, c t = -2 ∨ c t = 2) :
    0 ≤ betBank (fractionStakes halfBank) 1 c T :=
  fraction_bank_safe halfBank 2 1 (by norm_num) (by norm_num) c T hc (by intros; norm_num [halfBank])

end Tests.OnlineFractionStakesCanary
