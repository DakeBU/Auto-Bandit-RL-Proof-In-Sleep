import BanditRLProof.OnlineFairBank
import Tests.OnlineScaledCoin
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace Tests.OnlineFairBankCanary

open BanditRL.OnlineLower Tests.OnlineScaledCoinCanary

def priorSum : Bettor := fun _ t h => ∑ i : Fin t, h i

theorem after_one_sign :
    stake priorSum 1 (coinTape 3 (fun _ : Fin 2 => true)) 1 = 3 := by
  norm_num [stake, priorSum, coinTape, signedOutcome]

theorem second_payment_cancels :
    (∑ w : Fin 2 → Bool, coinTape 3 w 1 * stake priorSum 1 (coinTape 3 w) 1) = 0 := by
  exact fair_stake_total 2 1 (by decide) 3 1 priorSum

theorem four_path_budget :
    (∑ w : Fin 2 → Bool, betBank priorSum 1 (coinTape 3 w) 2) = 4 := by
  rw [fair_bank_total]
  norm_num

theorem borrowing_can_fail : betBank priorSum 1 (fun t => if t = 0 then 3 else -3) 2 = -8 := by
  norm_num [betBank, sum_range_succ, stake, priorSum]

theorem empty_time_sum (L ε : ℝ) (B : Bettor) :
    (∑ w : Fin 0 → Bool, betBank B ε (coinTape L w) 0) = ε := by
  rw [fair_bank_total]
  simp

end Tests.OnlineFairBankCanary
