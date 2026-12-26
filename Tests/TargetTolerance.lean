import BanditRLProof.RL.TargetTolerance

open BanditRLProof.RL.BellmanRank

namespace Tests.TargetToleranceCanary

theorem cap_boundary :
    targetScale 1 1 9 = 1 ∧ targetScale 1 1 10 = 1 ∧ targetScale 1 1 3 = 1/9 := by
  norm_num [targetScale]

theorem unit_goal :
    0 < targetTolerance 1 1 1 1 (1/4) ∧
    9 * (targetTolerance 1 1 1 1 (1/4) *
      Real.sqrt (rankLog 1 1 1 1 (targetTolerance 1 1 1 1 (1/4)))) ≤ 1/4 := by
  simpa using target_tolerance 1 1 1 1 (1/4) Nat.one_pos Nat.one_pos le_rfl le_rfl
    (by norm_num)

end Tests.TargetToleranceCanary
