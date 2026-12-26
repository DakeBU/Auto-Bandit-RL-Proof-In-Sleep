import BanditRLProof.RL.AscentStep
import Tests.GradientSmooth
import Mathlib.Tactic

open Finset
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

noncomputable section
namespace Tests.AscentStepCanary

open BanditRLProof.PolicyGradient Tests.GradientSmoothCanary

theorem reverse_direction :
    peak 2 + (-1) * inner ℝ (gradient peak 2) 3 - 2 * (-1)^2 / 2 * ‖(3:ℝ)‖^2 ≤
      peak (2 + (-1:ℝ) • (3:ℝ)) :=
  direction_lower (by norm_num) peak_smooth 2 3 (-1)

theorem signed_step_exact (x η : ℝ) :
    peak (x + η • gradient peak x) =
      peak x + η * ‖gradient peak x‖^2 - 2 * η^2 / 2 * ‖gradient peak x‖^2 := by
  rw [peak_grad, Real.norm_eq_abs, sq_abs]
  simp only [peak, smul_eq_mul]
  ring

theorem no_change (x : ℝ) :
    peak x + (0 : ℝ) * ‖gradient peak x‖^2 - 2 * 0^2 / 2 * ‖gradient peak x‖^2 ≤
      peak (x + (0:ℝ) • gradient peak x) :=
  ascent_gain (by norm_num) peak_smooth x 0

theorem half_step (x : ℝ) : x + (1/2:ℝ) • gradient peak x = 0 := by
  rw [peak_grad, smul_eq_mul]
  ring

theorem exact_increase (x : ℝ) :
    peak (x + (1/2:ℝ) • gradient peak x) - peak x = 1/4 * ‖gradient peak x‖^2 := by
  rw [signed_step_exact]
  ring

theorem oversized : peak (1 + (2:ℝ) • gradient peak 1) < peak 1 := by
  rw [peak_grad, smul_eq_mul]
  norm_num [peak]

end Tests.AscentStepCanary
