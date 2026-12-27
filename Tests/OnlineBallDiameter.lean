import BanditRLProof.OnlineBallDiameter
import Tests.OnlineAxisEnergy
import Tests.OnlineBoxDiameter
import Mathlib.Tactic

open Set Finset
noncomputable section
namespace Tests.OnlineBallDiameterCanary

open BanditRL.OnlineAdaGrad Tests.OnlineAxisEnergyCanary Tests.OnlineBoxDiameterCanary

theorem point_ball (c : Plane) :
    IsGreatest {z : ℝ | ∃ x ∈ Metric.closedBall c 0, ∃ y ∈ Metric.closedBall c 0,
      z = |x false - y false|} 0 := by
  simpa only [mul_zero] using (closed_ball_width c 0 (by norm_num) false).1

theorem offset_ball (i : Bool) :
    IsGreatest {z : ℝ | ∃ x ∈ Metric.closedBall (pairG 4 5) 3, ∃ y ∈ Metric.closedBall (pairG 4 5) 3,
      z = |x i - y i|} 6 := by
  convert (closed_ball_width (pairG 4 5) 3 (by norm_num) i).1 using 1
  norm_num

theorem ball_actual (c : Plane) :
    IsGreatest {z : ℝ | ∃ x ∈ Metric.closedBall c 1, ∃ y ∈ Metric.closedBall c 1,
      z = ‖x-y‖} 2 := by
  simpa only [mul_one] using (closed_ball_width c 1 (by norm_num) true).2

theorem ball_bound (g : ℕ → Plane) (T : ℕ) :
    3 * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) ≤ ∑ i, 3 * axisSize g T i :=
  (ball_width_estimate 3 (by norm_num) g T).2

theorem ball_factor (g : ℕ → Plane) (T : ℕ) :
    (1 / Real.sqrt 2) * (∑ i, 3 * axisSize g T i) ≤ 3 * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  simpa using (ball_width_estimate 3 (by norm_num) g T).1

theorem ball_single (g : ℕ → EuclideanSpace ℝ Unit) (T : ℕ) :
    4 * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) = ∑ i, 4 * axisSize g T i := by
  rw [← Finset.mul_sum, one_axis]

end Tests.OnlineBallDiameterCanary
