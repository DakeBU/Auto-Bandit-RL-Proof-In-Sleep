import BanditRLProof.RL.TabularCharges
import Tests.TabularBonus

namespace Tests.TabularChargesCanary

open Finset BanditRLProof.RL.TabularExploration
open Tests.TabularBonusCanary

local notation "OnlyState" => (fun _ _ : ℕ => (0 : Fin 1))

theorem fourth_visit : 2 * tabularBonus 1 0 1 3 ≤ 2 := by
  have t := double_bonus_le 1 0 1 3 (by norm_num)
  norm_num at t
  linarith

theorem zero_bonus_cost : 2 * tabularBonus 2 1 0 7 ≤ 0 := by
  have t := double_bonus_le 2 1 0 7 le_rfl
  rw [Real.sqrt_zero, mul_zero, zero_mul] at t
  exact t

theorem one_stage_charge (K : ℕ) :
    (∑ k ∈ range K, 2 * tabularBonus 1 0 1 (stageVisits OnlyState OnlyState 0 k (0,0))) ≤
      8 * Real.sqrt K := by
  simpa using tabular_bonus_sum OnlyState OnlyState 1 K 1 (by norm_num)

theorem two_episodes :
    (∑ k ∈ range 2, 2 * tabularBonus 1 0 2 (stageVisits OnlyState OnlyState 0 k (0,0))) ≤
      8 * Real.sqrt 4 := by
  have t := tabular_bonus_sum OnlyState OnlyState 1 2 2 (by norm_num)
  norm_num at t ⊢
  exact t

theorem singleton_refinement :
    2 * tabularBonus 1 0 (tabularLog 1 1 1 1 (1/2)) 0 ≤ 8 * Real.sqrt (Real.log 4) := by
  have t := refined_bonus_sum OnlyState OnlyState 1 1 (1/2) (by decide) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num [stage_visits_eq] at t
  exact t

theorem refinement_two_states (x : ℕ → ℕ → Fin 2) :
    2 * tabularBonus 1 0 (tabularLog 2 1 1 1 (1/2)) 0 ≤
      8 * (Real.sqrt 2 * Real.sqrt (Real.log 16)) := by
  have t := refined_bonus_sum x OnlyState 1 1 (1/2) (by decide) (by decide)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num [stage_visits_eq] at t
  exact t

end Tests.TabularChargesCanary
