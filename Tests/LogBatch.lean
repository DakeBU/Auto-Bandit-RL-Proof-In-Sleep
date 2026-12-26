import BanditRLProof.RL.LogBatch

open BanditRLProof.RL.BellmanRank

namespace Tests.LogBatchCanary

theorem zero_multiplier : logBatch 0 4 1 1 2 = 1 := by
  norm_num [logBatch]

theorem sign_independent (a b ε R : ℝ) (m : ℕ)
    (ha : 0 ≤ a) (hb : 1 ≤ b) (he : 0 < ε) (hr : 0 ≤ R)
    (hm : logBatch (-1) a b ε R ≤ m) :
    a*Real.log (b*m)+R ≤ ε^2*m := by
  simpa using (log_batch (-1) a b ε R m ha hb he hr hm).2

end Tests.LogBatchCanary
