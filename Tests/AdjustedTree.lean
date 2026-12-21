import BanditRLProof.RL.AdjustedTree
open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.AdjustedTreeCanary

theorem witness_shift :
    adjustedMean (1/6) testPair 0 3 1 (some [0]) 1 -
      treeMean (1/6) testPair 0 3 1 (some [0]) 1 = 13/36 := by
  have he := backup_failure.2.2.2.2
  dsimp only [treeBackup] at he
  rw [adjustedMean]
  linarith only [he.1,he.2]

theorem no_new_stop :
    treeNext (0 : Fin 2) (some [0]) 1 = referenceNext (some [0]) 1 ∧
      treeNext (0 : Fin 2) (some [0]) 1 ≠ none := by
  norm_num [treeNext,referenceNext]
  simp

theorem shallow_deviation :
    |adjustedMean (1/6) testPair 0 3 1 (some [0]) 1 -
      referenceMean (1/6) 3 1 (some [0]) 1| > 3/2 * (1/2:ℝ)^3 := by
  have ht := witness_shift
  have he : referenceMean (1/6) 3 1 (some [0]) 1 =
      treeMean (1/6) testPair 0 3 1 (some [0]) 1 := by
    norm_num [referenceMean,referenceNext,treeMean,treeNext]
    simp
  rw [he,ht]
  norm_num

theorem last_step :
    adjustedMean (1/6) testPair 0 2 1 (some [0]) 1 = 1/9 := by
  rw [adjustedMean,if_pos rfl,sub_zero]
  exact backup_failure.2.2.2.2.2

end Tests.AdjustedTreeCanary
