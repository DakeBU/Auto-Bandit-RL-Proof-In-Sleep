import BanditRLProof.RL.SelectionPenalty

open BanditRLProof.RL.BellmanRank

namespace Tests.SelectionPenaltyCanary

theorem signed_penalty :
    (-6:ℝ) ≤ 7 ∧ (-6:ℝ) + 2 ≤ 9 := by
  have h := selection_penalty 1 1 1 1 (-6) Nat.one_pos Nat.one_pos zero_lt_one le_rfl
    (by norm_num)
  norm_num at h ⊢

theorem one_scale (y : ℝ) (hy : y^2 ≤ 40) : y + 2 ≤ 9 := by
  have h := (selection_penalty 1 1 1 1 y Nat.one_pos Nat.one_pos zero_lt_one le_rfl
    (by simpa using hy)).2
  simpa using h

end Tests.SelectionPenaltyCanary
