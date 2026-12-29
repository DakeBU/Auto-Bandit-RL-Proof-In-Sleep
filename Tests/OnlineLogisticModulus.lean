import BanditRLProof.OnlineLogisticModulus
import Tests.OnlineSigmoidChange
import Tests.OnlineLogMargin
import Tests.OnlineLogMarginAxis
import Mathlib.Tactic

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace Tests.OnlineLogisticModulusCanary

open BanditRL.OnlineTraining Tests.OnlineSigmoidChangeCanary Tests.OnlineLogMarginCanary Tests.OnlineLogMarginAxisCanary

theorem label_positive :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (-(1 * inner ℝ (1:ℝ) w)))) univ (1/4) :=
  problem_4_4 (1:ℝ) (by norm_num) 1 (.inr rfl)

theorem label_negative :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (-(-1 * inner ℝ (1:ℝ) w)))) univ (1/4) :=
  problem_4_4 (1:ℝ) (by norm_num) (-1) (.inl rfl)

theorem smaller_radius :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (-(-1 * inner ℝ (1/2:ℝ) w)))) univ (1/16) := by
  rw [logistic_signed_modulus _ _ (.inl rfl)]
  norm_num [Real.norm_eq_abs]

theorem radius_matters :
    ¬ smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (-(1 * inner ℝ (2:ℝ) w)))) univ (1/4) := by
  rw [logistic_signed_modulus _ _ (.inr rfl)]
  norm_num [Real.norm_eq_abs]

theorem sign_matters :
    ¬ smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (-(2 * inner ℝ (1:ℝ) w)))) univ (1/4) := by
  have h : ¬ smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => Real.log (1 + Real.exp (inner ℝ (-2:ℝ) w))) univ (1/4) := by
    rw [log_margin_modulus]
    norm_num [Real.norm_eq_abs]
  have htwo (w : ℝ) : inner ℝ (-2:ℝ) w = -(2 * inner ℝ (1:ℝ) w) := by
    simpa using real_inner_smul_left (1:ℝ) w (-2:ℝ)
  simpa only [htwo] using h

theorem selected_only (z : Fin 2 → ℝ) (h : z 0 = 1) :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => logisticLoss z ![-1,4] w 0) univ (1/4) :=
  logistic_sample_smooth z _ 0 (by rw [h]; norm_num) (.inl rfl)

theorem zero_sample :
    smoothRelative (fun w : ℝ => ‖w‖)
      (fun w => logisticLoss ![0,2] ![1,-1] w 0) univ (1/4) :=
  logistic_sample_smooth _ _ 0 (by norm_num) (.inr rfl)

end Tests.OnlineLogisticModulusCanary
