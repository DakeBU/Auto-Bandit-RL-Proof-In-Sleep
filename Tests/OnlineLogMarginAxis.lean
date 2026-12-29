import BanditRLProof.OnlineLogMarginAxis
import Tests.OnlineSigmoidChange
import Tests.OnlineLogMargin
import Mathlib.Tactic

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace Tests.OnlineLogMarginAxisCanary

open BanditRL.OnlineTraining Tests.OnlineSigmoidChangeCanary Tests.OnlineLogMarginCanary

theorem axis_two (t u : ℝ) :
    |Real.sigmoid (t * 4) - Real.sigmoid (u * 4)| ≤ |t-u| := by
  have hs := log_margin_upper (2:ℝ) 1 (by norm_num [Real.norm_eq_abs])
  simpa [Real.norm_eq_abs, show (2:ℝ)^2 = 4 by norm_num] using
    log_margin_axis (2:ℝ) 1 hs t u

theorem axis_zero (t u : ℝ) :
    |Real.sigmoid (t * ‖(0:ℝ)‖^2) - Real.sigmoid (u * ‖(0:ℝ)‖^2)| ≤ 0 * |t-u| :=
  log_margin_axis (0:ℝ) 0 (log_margin_upper _ _ (by norm_num)) t u

theorem all_moduli (s : ℝ) :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (2:ℝ) w))) univ s ↔ 1 ≤ s := by
  rw [log_margin_modulus]
  norm_num [Real.norm_eq_abs]

theorem excludes_half :
    ¬ smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (2:ℝ) w))) univ (1/2) := by
  rw [log_margin_modulus]
  norm_num [Real.norm_eq_abs]

theorem constant_modulus :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (0:ℝ) w))) univ 0 := by
  rw [log_margin_modulus]
  norm_num

theorem constant_excludes_negative :
    ¬ smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (0:ℝ) w))) univ (-1) := by
  rw [log_margin_modulus]
  norm_num

end Tests.OnlineLogMarginAxisCanary
