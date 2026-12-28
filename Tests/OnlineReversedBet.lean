import BanditRLProof.OnlineReversedBet
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineOrigin
open BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace Tests.OnlineReversedBetCanary

open BanditRL.OnlineLower

theorem first_regret :
    linearCost (fun _ _ => (2:ℝ)) (fun _ => 3) 4 1 = -6 := by
  norm_num [real_regret_sum,linearRun]

theorem even_at_zero (c : ℕ → ℝ) :
    ∀ i < 0, ‖(-c) i‖ = (0:ℝ) :=
  reverse_legal 0 0 le_rfl c (by simp)

theorem reversed_endpoints (t : ℕ) :
    ‖(-(fun _ : ℕ => (-7:ℝ))) t‖ = (7:ℝ) :=
  reverse_legal (t+1) 7 (by norm_num) _ (fun _ _ => Or.inl rfl) t (Nat.lt_succ_self _)

theorem policy_sees_negative :
    linearRun (fun t h => if hi : 0 < t then h ⟨0,hi⟩ else 0)
      (-(fun _ : ℕ => (2:ℝ))) 1 = -2 := by
  norm_num [linearRun]

theorem first_stake :
    reversedFraction (fun _ _ => (3:ℝ)) 6 0 (fun _ => 4) = 1/2 := by
  norm_num [reversedFraction,originFraction,real_regret_sum]

theorem empty_balance :
    reversedFraction (fun _ _ => (3:ℝ)) 0 0 (fun _ => 4) = 0 := by
  simp [reversedFraction,originFraction,real_regret_sum]

end Tests.OnlineReversedBetCanary
