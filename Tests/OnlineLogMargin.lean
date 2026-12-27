import BanditRLProof.OnlineLogMargin
import Tests.OnlineSigmoidChange
import Mathlib.Tactic

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace Tests.OnlineLogMarginCanary

open BanditRL.OnlineTraining Tests.OnlineSigmoidChangeCanary

theorem softplus_at_zero :
    HasDerivAt (fun x => Real.log (1 + Real.exp x)) (1/2) 0 := by
  simpa [one_div] using log_sum_exp_slope 0

theorem gradient_two :
    gradient (fun w : ℝ => Real.log (1 + Real.exp (inner ℝ (2:ℝ) w))) 0 = 1 := by
  rw [(log_margin_gradient (2:ℝ) 0).gradient]
  norm_num

theorem gradient_negative :
    gradient (fun w : ℝ => Real.log (1 + Real.exp (inner ℝ (-2:ℝ) w))) 0 = -1 := by
  rw [(log_margin_gradient (-2:ℝ) 0).gradient]
  norm_num

theorem gradient_zero (t : ℝ) :
    gradient (fun w : ℝ => Real.log (1 + Real.exp (inner ℝ (0:ℝ) w))) t = 0 := by
  rw [(log_margin_gradient (0:ℝ) t).gradient]
  simp

theorem distance_two :
    ‖gradient (fun w : ℝ => Real.log (1 + Real.exp (inner ℝ (2:ℝ) w))) 2 -
      gradient (fun w : ℝ => Real.log (1 + Real.exp (inner ℝ (2:ℝ) w))) (-1)‖ ≤ 3 := by
  convert log_margin_change (2:ℝ) 2 (-1) using 1
  norm_num [Real.norm_eq_abs]

theorem radius_two :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (2:ℝ) w))) univ 1 :=
  log_margin_upper _ _ (by norm_num [Real.norm_eq_abs])

theorem weak_radius :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (1:ℝ) w))) univ 2 :=
  log_margin_upper _ _ (by norm_num)

end Tests.OnlineLogMarginCanary
