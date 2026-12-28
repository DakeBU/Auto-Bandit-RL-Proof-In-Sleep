import BanditRLProof.OnlineTapePrice
import Tests.OnlineReversedBet
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineOrigin
open BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace Tests.OnlineTapePriceCanary

open BanditRL.OnlineLower Tests.OnlineReversedBetCanary

theorem positive_return :
    5 - linearCost (fun _ _ => (3:ℝ)) (-(fun _ : ℕ => 2)) 0 1 = 11 := by
  norm_num [real_regret_sum,linearRun]

theorem exhausted :
    6 - linearCost (fun _ _ => (3:ℝ)) (-(fun _ : ℕ => -2)) 0 1 = 0 := by
  norm_num [real_regret_sum,linearRun]

theorem no_step (A : LinearPolicy (E := ℝ)) (c : ℕ → ℝ) :
    (0:ℝ) - linearCost A (-c) 0 0 =
      0 * ∏ t ∈ range 0, (1 + c t * reversedFraction A 0 t (fun j => c j.val)) :=
  reverse_product A 0 2 0 (by norm_num) (by simp [real_regret_sum]) c (by simp) 0 le_rfl

theorem unit_exhausted :
    reversedFraction (fun _ _ => (0:ℝ)) 0 1 (fun _ => -1) = 0 := by
  simp [reversedFraction,originFraction]

theorem one_round_endpoint :
    |reversedFraction (fun _ _ => (2:ℝ)) 2 0 (fun _ => 1)| ≤ 1/1 := by
  have h : ∀ g : ℕ → ℝ, (∀ i < 1, ‖g i‖ ≤ 1) →
      linearCost (fun _ _ => (2:ℝ)) g 0 1 ≤ 2 := by
    intro g hg
    have u := hg 0 (by decide)
    rw [Real.norm_eq_abs] at u
    simp only [real_regret_sum,sum_range_one,linearRun]
    linarith [(abs_le.mp u).2]
  exact (reverse_fraction _ 1 1 2 (by norm_num) h (fun _ => 1)
    (fun _ _ => Or.inr rfl) 0 (by decide)).2

theorem terminal_pair :
    ∃ c : ℕ → ℝ, (∀ i < 2, c i = -1 ∨ c i = 1) ∧ 2 ≤ |ktPrefix c 2| ∧
      (∑ t ∈ range 2, c t * linearRun (fun _ _ => (0:ℝ)) (-c) t) ≤
        3/2 * (2/Real.sqrt 2+1) * Real.exp (2/2 + 31/10/2^3) - 1 := by
  have z : ∀ g : ℕ → ℝ, (∀ i < 2, ‖g i‖ ≤ 1) →
      linearCost (fun _ _ => (0:ℝ)) g 0 2 ≤ 1 := by simp [real_regret_sum,linearRun]
  simpa only [Nat.cast_ofNat,Nat.cast_one,one_pow,mul_one] using
    priced_tape _ 2 1 (by decide) (by decide) (by decide) (by decide) 1 1
      (by norm_num) (by norm_num) z

end Tests.OnlineTapePriceCanary
