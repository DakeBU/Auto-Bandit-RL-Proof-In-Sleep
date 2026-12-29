import BanditRLProof.OnlineBallConjugate

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRL.OnlineBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineBallConjugateCanary

theorem zero_gradient :
    HasGradientAt (fun v => (fenchelConjugate
      (restrictedPenalty {y : ℝ | ‖y‖ ≤ 1} (fun y => ‖y‖^2/2)) v).toReal) 0 (0 : ℝ) := by
  simpa [clip_inside (0:ℝ) (by simp)] using (ball_conjugate (0:ℝ)).2.2.1

theorem unit_value :
    fenchelConjugate (restrictedPenalty {y : ℝ | ‖y‖ ≤ 1} (fun y => ‖y‖^2/2)) 1 =
      ((1/2:ℝ):EReal) := by
  simpa using (ball_conjugate (1:ℝ)).2.1

end Tests.OnlineBallConjugateCanary
