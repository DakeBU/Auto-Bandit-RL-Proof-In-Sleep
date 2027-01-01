import BanditRLProof.RL.RankScale

open BanditRLProof.RL.BellmanRank

namespace Tests.RankScaleCanary

theorem budgets_three_four :
    rankRatio 3 4 2 = 37 ∧ rankRidge 3 4 2 = 9/37 ∧ rankRidge 3 4 2 * 4^2 < 2^2 := by
  norm_num [rankRatio,rankRidge]

theorem unit_log :
    rankLog 1 1 1 1 1 = 1 + Real.log 2 := by
  norm_num [rankLog,rankRatio]
  rw [Real.log_mul (by positivity) (by norm_num),Real.log_exp]

end Tests.RankScaleCanary
