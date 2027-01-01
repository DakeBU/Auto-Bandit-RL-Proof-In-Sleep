import BanditRLProof.RL.LinearSchedule

open BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.LinearScheduleCanary

theorem threshold (H d : ℕ) (hh : 0 < H) (hd : 0 < d) :
    let ε := targetTolerance H d 1 (max 1 (2*0)) 2
    let p := (1/2) / (rankRounds H d 1 (max 1 (2*0)) ε * (H:ℝ))
    qRadius d (linearBatch H d 0 ε p) 0 H p ≤ ε := by
  intro ε p
  exact (linear_schedule H d _ 0 (1/2) 2 hh hd le_rfl (by norm_num) (by norm_num)
    (by norm_num) le_rfl).2.2.2.2.2.1

theorem larger_batch (n : ℕ) :
    let ε := targetTolerance 1 1 1 (max 1 (2*1)) 1
    let T := rankRounds 1 1 1 (max 1 (2*1)) ε
    let p := (1/2) / (T * ((1:ℕ):ℝ))
    0 < p ∧ p < 1 ∧ qRadius 1 (linearBatch 1 1 1 ε p + n) 1 (1:ℕ) p ≤ ε := by
  intro ε T p
  have h := linear_schedule 1 1 (linearBatch 1 1 1 ε p + n) 1 (1/2) 1 Nat.one_pos
    Nat.one_pos zero_le_one (by norm_num) (by norm_num) zero_lt_one (Nat.le_add_right _ n)
  exact ⟨h.2.2.1,h.2.2.2.1,h.2.2.2.2.2.1⟩

end Tests.LinearScheduleCanary
