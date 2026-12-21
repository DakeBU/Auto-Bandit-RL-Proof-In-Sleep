import BanditRLProof.RL.LinearTree
open Matrix BanditRLProof.FixedRegression BanditRLProof.StageControl
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.LinearTreeCanary

theorem root_feature {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ) (v : A → Fin d → ℝ)
    (a : A) :
    treeFeature ρ v (some [],a) = v a := by
  simp [treeFeature,carryVec,decay]

theorem terminal_feature {A : Type*} [DecidableEq A] {d : ℕ} (ρ : ℝ)
    (v : A → Fin d → ℝ) (a : A) :
    treeFeature ρ v (none,a) = 0 := by
  rfl

theorem tight_root :
    treeScore (1/6) testPair 0 (some [],1) = 1/6 := by
  norm_num [treeScore,table,root_feature,testPair,dotProduct,Fin.sum_univ_two]

theorem after_other :
    treeScore (1/6) testPair 0 (some [1],0) = 2/3 ∧
      treeScore (1/6) testPair 0 (some [1],1) = 0 := by
  norm_num [treeScore,table,treeFeature,carryVec,decay,testPair,dotProduct,Fin.sum_univ_two]

end Tests.LinearTreeCanary
