import BanditRLProof.RL.SufficientBatch

open BanditRLProof.RL.BellmanRank

namespace Tests.SufficientBatchCanary

theorem zero_loss_floor :
    sufficientBatch 0 1 1 1 (1/2) 1 = 1 := by
  norm_num [sufficientBatch]

theorem computed_threshold :
    sufficientBatch 1 1 1 1 (1/2) 1 = 3 := by
  have h : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = (2:ℝ)^2 by norm_num,Real.log_pow]
    norm_num
  have ht : ⌈2 * Real.log 4⌉₊ = 3 := by
    rw [Nat.ceil_eq_iff (by decide),h]
    norm_num
    constructor <;> linarith only [Real.log_two_gt_d9,Real.log_two_lt_d9]
  norm_num [sufficientBatch,ht]

end Tests.SufficientBatchCanary
