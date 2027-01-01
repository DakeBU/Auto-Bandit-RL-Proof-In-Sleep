import BanditRLProof.RL.FiniteSchedule

open BanditRLProof.RL.BellmanRank

namespace Tests.FiniteScheduleCanary

theorem minimal_allowed_batch (α : ℝ) (ha : 0 < α) :
    let ε := targetTolerance 1 1 1 1 α
    let T := rankRounds 1 1 1 1 ε
    let m := sufficientBatch 3 1 1 T (1/2) ε
    0 < T ∧ 0 < m ∧ finiteRadius 3 1 m ((1/2)/T) ≤ ε := by
  intro ε T m
  obtain ⟨_,ht,hm,hr,_⟩ := finite_schedule 1 1 1 m 1 1 3 (1/2) α Nat.one_pos
    Nat.one_pos Nat.one_pos le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) ha le_rfl
  exact ⟨ht,hm,by simpa using hr⟩

theorem larger_batch (m : ℕ) :
    let ε := targetTolerance 2 1 1 1 1
    let T := rankRounds 2 1 1 1 ε
    let n := sufficientBatch 6 2 2 T (1/2) ε + m
    finiteRadius 6 2 n ((1/2)/(T*(2:ℝ))) ≤ ε := by
  intro ε T n
  have h := finite_schedule 2 1 2 n 1 1 6 (1/2) 1 (by decide) Nat.one_pos
    (by decide) le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num) zero_lt_one
    (Nat.le_add_right _ _)
  simpa using h.2.2.2.1

end Tests.FiniteScheduleCanary
