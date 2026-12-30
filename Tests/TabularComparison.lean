import BanditRLProof.RL.TabularComparison
import Tests.TabularBackup
import Tests.TabularGreedy

namespace Tests.TabularComparisonCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.TabularBackupCanary
open Tests.TabularGreedyCanary

theorem first_positive :
    (1:ℝ) ≤ 2 * Real.sqrt (1/2) := by
  have t := positive_radius 1 1 1 (by decide) (by norm_num)
  norm_num at t ⊢
  exact t

theorem third_positive :
    (2:ℝ) * Real.sqrt (4/3) ≤ 4 := by
  have t := positive_radius 2 3 4 (by decide) (by norm_num)
  norm_num at t ⊢
  exact t

theorem zero_uses_cap : (2:ℝ) ≤ tabularBonus 4 2 (Real.log 2) 0 := by
  have t := capped_radius 4 2 0 (Real.log 2) (by decide) le_rfl
  norm_num at t
  exact t

theorem both_cases (n : ℕ) :
    (1:ℝ) ≤ tabularBonus 1 0 (Real.log 2) n ∨ 0 < n := by
  have t := capped_radius 1 0 n (Real.log 2) (by decide) le_rfl
  norm_num at t
  exact t.imp_right And.left

theorem no_positive_premise : (2:ℝ) ≤ 1 + tabularBonus 2 0 1 0 + 0 :=
  local_optimism 2 0 0 1 1 (-5) 0 2 (by decide) (by linarith [Real.log_two_lt_d9])
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by simp)

theorem exact_continuation : (1:ℝ) ≤ 0 + tabularBonus 3 1 1 5 + 1 :=
  local_optimism 3 1 5 1 0 1 1 1 (by decide) (by linarith [Real.log_two_lt_d9])
    le_rfl (by norm_num) (by norm_num) le_rfl (by intro; simp)

theorem two_larger :
    envelope (fun _ : Fin 1 × Fin 2 => 1) 0 ≤
      tabularV 1 (fun _ : Fin 1 × Fin 2 => 3) 0 :=
  optimistic_max 1 _ _ (by intro; norm_num) (by intro; norm_num) 0

theorem empty_budget :
    envelope (fun _ : Fin 1 × Fin 2 => 0) 0 ≤
      tabularV 0 (fun _ : Fin 1 × Fin 2 => 2) 0 :=
  optimistic_max 0 _ _ (by intro; norm_num) (by intro; norm_num) 0

end Tests.TabularComparisonCanary
