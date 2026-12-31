import BanditRLProof.RL.TabularBackup

namespace Tests.TabularBackupCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

local notation "FixedR" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) => (1:ℝ))
local notation "FixedP" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) (_ : Fin 1) => (1:ℝ))

theorem boundary_value : tabularV 0 (tabularQ FixedR FixedR FixedP 0) 0 = 0 :=
  tabular_terminal FixedR FixedR FixedP 0

theorem unused_data (r b : ℕ → Fin 1 × Fin 2 → ℝ)
    (P : ℕ → Fin 1 × Fin 2 → Fin 1 → ℝ) :
    tabularV 0 (tabularQ r b P 0) 0 = 0 :=
  tabular_terminal r b P 0

theorem last_raw : tabularQ FixedR FixedR FixedP 1 (0,0) = 2 := by
  have t := equation_6_2 FixedR FixedR FixedP 2 1 (by decide) (0,0)
  norm_num [tabular_terminal] at t
  exact t

theorem last_capped : tabularV 1 (tabularQ FixedR FixedR FixedP 1) 0 = 1 := by
  have t := tabular_value_rule 2 1 (by decide) (tabularQ FixedR FixedR FixedP 1) 0
  norm_num [iSup_unique, last_raw] at t
  exact t

theorem first_raw : tabularQ FixedR FixedR FixedP 2 (0,0) = 3 := by
  have t := equation_6_2 FixedR FixedR FixedP 2 0 (by decide) (0,0)
  norm_num [Fin.sum_univ_one,last_capped] at t
  exact t

theorem negative_table :
    tabularV 1 (fun _ : Fin 1 × Fin 1 => -2) 0 = -2 := by
  have t := tabular_value_rule 1 0 (by decide) (fun _ : Fin 1 × Fin 1 => -2) 0
  norm_num at t
  exact t

theorem one_left : tabularV 1 (tabularQ FixedR FixedR FixedP 1) 0 ≤ 1 := by
  simpa only [Nat.cast_one] using (tabular_value_range FixedR FixedR FixedP 1
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) 0).2

theorem nonneg_two : 0 ≤ tabularV 2 (tabularQ FixedR FixedR FixedP 2) 0 :=
  (tabular_value_range FixedR FixedR FixedP 2
    (by intros; norm_num) (by intros; norm_num) (by intros; norm_num) 0).1

end Tests.TabularBackupCanary
