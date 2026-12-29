import BanditRLProof.OnlineScaledCoin
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace Tests.OnlineScaledCoinCanary

open BanditRL.OnlineLower

theorem scaled_three : coinTape 3 (fun _ : Fin 2 => true) 0 = 3 := by
  norm_num [coinTape, signedOutcome]

theorem scaled_negative : coinTape 3 (fun _ : Fin 2 => false) 1 = -3 := by
  norm_num [coinTape, signedOutcome]

theorem horizon_suffix (w : Fin 2 → Bool) : coinTape 3 w 2 = 0 := by
  simp [coinTape]

theorem signed_total : ktPrefix (coinTape 3 (fun _ : Fin 2 => false)) 2 = -6 := by
  rw [coin_tape_sum]
  norm_num [signedOutcome]

theorem first_without_feedback (B : Bettor) (w v : Fin 2 → Bool) :
    stake B 1 (coinTape 3 w) 0 = stake B 1 (coinTape 3 v) 0 := by
  exact stake_before_coin 3 1 B (0 : Fin 2) w v (by simp)

end Tests.OnlineScaledCoinCanary
