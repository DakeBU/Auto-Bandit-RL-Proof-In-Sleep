import BanditRLProof.RL.CompatibleTolerance

open BanditRLProof.RL.BellmanRank

namespace Tests.CompatibleToleranceCanary

theorem count_decreases :
    rankRounds 2 3 4 5 2 ≤ rankRounds 2 3 4 5 1 :=
  rounds_antitone 2 3 4 5 (by decide) (by decide) 1 2 zero_lt_one (by norm_num)

theorem ample_tolerance :
    ∃ ε : ℝ, 100 ≤ ε ∧ rankRounds 1 1 1 1 ε ≤ rankRounds 1 1 1 1 1 := by
  obtain ⟨ε,_,_,ht,_,_,hb⟩ := compatible_tolerance 1 1 1 1 1 (1/2) (fun _ _ => 100)
    Nat.one_pos Nat.one_pos Nat.one_pos le_rfl le_rfl (by norm_num) (by norm_num)
  exact ⟨ε,hb,ht⟩

end Tests.CompatibleToleranceCanary
