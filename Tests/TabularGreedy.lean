import BanditRLProof.RL.TabularGreedy
import Tests.TabularBackup

namespace Tests.TabularGreedyCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.TabularBackupCanary

local notation "TwoScores" => (fun p : Fin 1 × Fin 2 => (Fin.val (Prod.snd p):ℝ) + 2)

theorem prefer_larger : 3 ≤ TwoScores (0,tabularGreedy TwoScores 0) := by
  have t := tabular_greedy_max TwoScores 0 1
  norm_num at t
  exact t

theorem avoid_smaller : tabularGreedy TwoScores 0 ≠ 0 := by
  intro h
  have t := tabular_greedy_max TwoScores 0 1
  rw [h] at t
  norm_num at t

theorem both_above_cap : tabularV 1 TwoScores 0 = 1 := by
  rw [tabular_greedy_value, Nat.cast_one, min_eq_left]
  exact le_trans (by norm_num : (1:ℝ) ≤ 3) prefer_larger

theorem equal_scores :
    tabularV 2 (fun _ : Fin 1 × Fin 2 => 1) 0 = 1 := by
  rw [tabular_greedy_value]
  norm_num

theorem false_tie_exists :
    ∃ q : Fin 1 × Fin 2 → ℝ, min (1:ℝ) (q (0,0)) = min (1:ℝ) (q (0,1)) ∧
      q (0,0) ≠ q (0,1) := by
  obtain ⟨q, _, he, ht, _⟩ := clipping_tie
  exact ⟨q, he, ne_of_lt ht⟩

theorem tied_zero_can_lose :
    ∃ q : Fin 1 × Fin 2 → ℝ, min (1:ℝ) (q (0,0)) = min (1:ℝ) (q (0,1)) ∧
      tabularGreedy q 0 ≠ 0 := by
  obtain ⟨q, _, he, _, hg⟩ := clipping_tie
  exact ⟨q, he, hg ▸ by decide⟩

end Tests.TabularGreedyCanary
