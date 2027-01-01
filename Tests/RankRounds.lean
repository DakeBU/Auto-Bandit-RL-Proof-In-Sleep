import BanditRLProof.RL.RankRounds

open BanditRLProof.RL.BellmanRank

namespace Tests.RankRoundsCanary

theorem positive_rounds (ε : ℝ) (he : 0 < ε) : 8 ≤ rankRounds 1 1 1 1 ε := by
  have h := (rank_rounds 1 1 1 1 ε Nat.one_pos Nat.one_pos le_rfl le_rfl he).2.1
  have hl := (rank_scale 1 1 1 1 ε Nat.one_pos Nat.one_pos le_rfl le_rfl he).2.1
  have h' : (8:ℝ) ≤ rankRounds 1 1 1 1 ε := by norm_num at h; linarith
  exact_mod_cast h'

theorem strict_rounding :
    ⌈(17:ℝ)/2⌉₊ = 9 ∧ ⌈(9:ℝ)⌉₊ = 9 := by
  have h : ⌈(17:ℝ)/2⌉₊ ≤ 9 := Nat.ceil_le.mpr (by norm_num)
  have h' : ¬ ⌈(17:ℝ)/2⌉₊ ≤ 8 := by rw [Nat.ceil_le]; norm_num
  exact ⟨by omega,by norm_num⟩

end Tests.RankRoundsCanary
