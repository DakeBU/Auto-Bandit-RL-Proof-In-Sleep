import BanditRLProof.RL.EliminationSet

open BanditRLProof.RL.BellmanRank

namespace Tests.EliminationSetCanary

theorem strict_history (R : ℝ) :
    survivors 2 R (fun i _ (_ : Bool) => if i = 1 then (99:ℝ) else 0) 1 = Set.univ := by
  ext g
  simp [survivors,sq_nonneg]

theorem each_stage :
    () ∈ survivors 2 1 (fun _ _ _ => 1) 1 ∧
    () ∉ survivors 2 1 (fun _ _ _ => 1) 2 := by
  norm_num [survivors,Finset.sum_range_succ]
  exact ⟨0,by decide⟩

end Tests.EliminationSetCanary
