import BanditRLProof.RL.SupportSchedule

open BanditRLProof.RL.BellmanRank

namespace Tests.SupportScheduleCanary

theorem single_support (m : ℕ) :
    let ε := targetTolerance 1 2 1 1 (1/2)
    let T := rankRounds 1 2 1 1 ε
    supportBatch 2 1 2 2 ε (Real.log ((T:ℝ)/(1/20))) ≤ m →
    supportRadius 2 1 2 2 m (1/20 / T) ≤ ε := by
  intro ε T hm
  have hs := support_schedule 1 2 1 m 2 1 1 2 1 (1/20) (1/2) 0 Nat.one_pos
    (by decide) Nat.one_pos (by decide) le_rfl le_rfl (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by simpa [T,ε] using hm)
  simpa [T,ε] using hs.2.2.2.1

theorem many_supports (n m : ℕ) (hn : 0 < n) :
    let ε := targetTolerance 2 1 1 1 1
    let T := rankRounds 2 1 1 1 ε
    supportBatch 3 1 2 1 ε (Real.log n + Real.log (T*(2:ℝ)/(1/2))) ≤ m →
    0 < m := by
  intro ε T hm
  exact (support_schedule 2 1 n m 2 1 1 3 1 (1/2) 1 (Real.log n) (by decide) Nat.one_pos
    hn (by decide) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    zero_lt_one le_rfl (by simpa using hm)).2.2.1

end Tests.SupportScheduleCanary
