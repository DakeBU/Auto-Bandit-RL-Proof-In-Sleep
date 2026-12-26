import BanditRLProof.RL.ToleranceLog

open BanditRLProof.RL.BellmanRank

namespace Tests.ToleranceLogCanary

theorem upper_endpoint :
    0 < Real.sqrt (1 / (3 * rankLog 1 1 1 1 1)) ∧
    rankLog 1 1 1 1 (Real.sqrt (1 / (3 * rankLog 1 1 1 1 1))) ≤
      3 * rankLog 1 1 1 1 1 :=
  tolerance_log 1 1 1 1 1 Nat.one_pos Nat.one_pos le_rfl le_rfl zero_lt_one le_rfl

theorem strict_scale :
    rankLog 3 2 2 4 (Real.sqrt ((1/5) / (3 * rankLog 3 2 2 4 (1/5)))) ≤
      3 * rankLog 3 2 2 4 (1/5) :=
  (tolerance_log 3 2 2 4 (1/5) (by decide) (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2

end Tests.ToleranceLogCanary
