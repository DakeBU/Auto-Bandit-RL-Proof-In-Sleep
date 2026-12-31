import BanditRLProof.RL.TabularBonus

namespace Tests.TabularBonusCanary

open Finset BanditRLProof.RL.TabularExploration

local notation "SmallX" => (fun _ _ : ℕ => (0 : Fin 1))

theorem lower_log :
    Real.log 2 ≤ tabularLog 1 1 1 1 (1/2) :=
  (tabular_log_range 1 1 1 1 (1/2) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num)).1

theorem larger_table :
    tabularLog 2 1 1 1 (1/2) ≤ Real.log 16 := by
  have t := (tabular_log_range 2 1 1 1 (1/2) (by decide) (by decide) (by decide)
    (by decide) (by norm_num) (by norm_num)).2
  norm_num at t
  exact t

theorem initial_rule :
    tabularBonus 1 0 (tabularLog 1 1 1 1 (1/2)) 0 =
      min 1 (2 * Real.sqrt (Real.log 4)) := by
  have t := equation_6_1 SmallX SmallX 1 1 (1/2) 0 0 (0,0)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num [stage_visits_eq] at t
  exact t

theorem later_rule :
    tabularBonus 2 1 (tabularLog 1 1 2 2 (1/2)) 1 =
      min 1 (4 * (Real.sqrt (Real.log 16) / Real.sqrt 2)) := by
  have t := equation_6_1 SmallX SmallX 2 2 (1/2) 1 1 (0,0)
    (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num [stage_visits_eq] at t
  exact t

theorem zero_scale_cost : 0 ≤ tabularBonus 2 1 0 10 :=
  (tabular_bonus_range 2 1 0 10 (by decide)).1

theorem last_cap (n : ℕ) (L : ℝ) : tabularBonus 10 9 L n ≤ 1 := by
  convert (tabular_bonus_range 10 9 L n (by decide)).2 using 1
  norm_num

theorem first_at_last : tabularBonus 6 5 (Real.log 2) 0 = 1 := by
  rw [tabular_first_bonus _ _ _ (by decide) le_rfl]
  norm_num

theorem single_scale : tabularBonus 1 0 (tabularLog 1 1 1 1 (1/2)) 0 = 1 := by
  simpa using tabular_first_bonus 1 0 _ (by decide) lower_log

end Tests.TabularBonusCanary
