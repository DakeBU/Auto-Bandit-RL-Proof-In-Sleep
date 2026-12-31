import BanditRLProof.OnlineQuarticRemainder

namespace Tests.OnlineQuarticRemainderCanary

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader
open scoped InnerProductSpace

theorem origin_remainder (y : ℝ) :
    quarticPair 0 y - (quarticPair 0 0 + quarticFeedback 0 0 * y) =
      y^2/8 * ((y-2)^2+3) := by
  linarith only [first_loss_remainder 0 y]

theorem moved_remainder :
    quarticPair 0 (5/4) - (quarticPair 0 1 + quarticFeedback 0 1 * (5/4-1)) = 17/2048 := by
  rw [first_loss_remainder]
  norm_num

theorem second_center (y : ℝ) :
    quarticPair 1 y - (quarticPair 1 1 + quarticFeedback 1 1 * (y-1)) = (y-1)^2/8 :=
  second_loss_remainder 1 one_ne_zero _ _

theorem charged_distance :
    quarticPair 1 0 - (quarticPair 1 1 + quarticFeedback 1 1 * (0-1)) = 1/8 := by
  rw [second_loss_remainder 1 one_ne_zero]
  norm_num

theorem uniform_far_left (x : ℝ) :
    quarticPair 0 x + quarticFeedback 0 x * (-2-x) + (1/4)/2 * (x-(-2))^2 ≤ quarticPair 0 (-2) :=
  quartic_uniform _ _ _

theorem uniform_at_equal_points (i : ℕ) (x : ℝ) :
    quarticPair i x + quarticFeedback i x * (x-x) + (1/4)/2 * (x-x)^2 ≤ quarticPair i x :=
  quartic_uniform _ _ _

theorem everywhere_first (p : ℝ) :
    (SourceSubdifferential (fun z => (quarticPair 0 z : EReal)) p).Nonempty :=
  ⟨_,(quartic_supports 0).2 p⟩

theorem second_is_proper :
    SourceProper (fun z => (quarticPair 1 z : EReal)) := (quartic_supports 1).1

end Tests.OnlineQuarticRemainderCanary
