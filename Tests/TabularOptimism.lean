import BanditRLProof.RL.TabularOptimism
import Tests.TabularBackup
import Tests.TabularGreedy
import Tests.TabularComparison

namespace Tests.TabularOptimismCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.TabularBackupCanary
open Tests.TabularGreedyCanary
open Tests.TabularComparisonCanary

local notation "OneModel" => (Model.mk
  (fun _ => ProbabilityTheory.Kernel.deterministic (fun _ => (0 : Fin 1)) measurable_const)
  (fun _ => inferInstance) (fun _ _ => (1:ℝ)) (fun _ => measurable_const)
  (fun _ _ => And.intro zero_le_one le_rfl) : Model (Fin 1) (Fin 1))
local notation "OnePair" => (fun _ _ : ℕ => (0 : Fin 1))
local notation "OneRow" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) (_ : Fin 1) => (1 : ℝ))
local notation "NoCounts" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) => (0 : ℕ))

theorem first_backup :
    bell OneModel 1 (0,0) ≤ 1 + tabularBonus 1 0 (Real.log 2) 0 +
      ∑ _z : Fin 1, (1:ℝ) * 0 :=
  optimistic_backup OneModel 1 0 (by decide) _ le_rfl (0,0) 0 (fun _ => 1) (fun _ => 0)
    (by intros; norm_num) (by intros; simp [envelope,bell]) (by simp)

theorem known_backup :
    bell OneModel 1 (0,0) ≤ 1 + tabularBonus 1 0 (Real.log 2) 1 +
      ∑ _z : Fin 1, (1:ℝ) * 1 :=
  optimistic_backup OneModel 1 0 (by decide) _ le_rfl (0,0) 1 (fun _ => 1) (fun _ => 1)
    (by intros; norm_num) (by intros; simp [envelope,bell])
    (by intro; simp [envelope,bell])

theorem empty_table_optimism (s : Fin 1) :
    envelope (bell OneModel 2) s ≤ tabularV 2
      (tabularQ (Model.r OneModel) (fun i _ => tabularBonus 2 (2-(i+1)) (Real.log 2) 0) OneRow 2) s :=
  optimistic_table OneModel 2 _ le_rfl NoCounts OneRow (by intros; norm_num)
    (by simp) 2 le_rfl s

theorem terminal_optimism :
    envelope (bell OneModel 0) 0 ≤ tabularV 0
      (tabularQ (Model.r OneModel) (fun i _ => tabularBonus 1 (1-(i+1)) (Real.log 2) 0) OneRow 0) 0 :=
  optimistic_table OneModel 1 _ le_rfl NoCounts OneRow (by intros; norm_num)
    (by simp) 0 (by decide) 0

theorem first_planned_value :
    envelope (bell OneModel 1) 0 ≤ tabularV 1 (tabularQ (Model.r OneModel)
      (fun i p => tabularBonus 1 (1-(i+1)) (tabularLog 1 1 1 1 (1/2))
        (stageVisits OnePair OnePair (1-(i+1)) 0 p))
      (fun i p => stageModel OnePair OnePair (1-(i+1)) 0 p (OneRow i p)) 1) 0 :=
  lemma_6_4 OneModel OnePair OnePair 1 1 0 (1/2) (by decide) (by decide) (by norm_num)
    (by norm_num) OneRow (by intros; norm_num) (by intros; simp)
    (by simp [stage_visits_eq]) 0 (by decide) 0

theorem repeated_planned_value :
    envelope (bell OneModel 1) 0 ≤ tabularV 1 (tabularQ (Model.r OneModel)
      (fun i p => tabularBonus 1 (1-(i+1)) (tabularLog 1 1 1 2 (1/2))
        (stageVisits OnePair OnePair (1-(i+1)) 1 p))
      (fun i p => stageModel OnePair OnePair (1-(i+1)) 1 p (OneRow i p)) 1) 0 :=
  lemma_6_4 OneModel OnePair OnePair 1 2 1 (1/2) (by decide) (by decide) (by norm_num)
    (by norm_num) OneRow (by intros; norm_num) (by intros; simp)
    (by
      intro i hi p _
      have hi0 : i = 0 := by omega
      subst i
      simp [envelope,bell]
      positivity) 0 (by decide) 0

end Tests.TabularOptimismCanary
