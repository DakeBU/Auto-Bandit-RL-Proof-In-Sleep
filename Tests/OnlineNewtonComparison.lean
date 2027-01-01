import BanditRLProof.OnlineNewtonComparison

namespace Tests.OnlineNewtonComparisonCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_ons_square_slope_zero : deriv (fun u : ℝ => u^2) 0 = 0 := by
  rw [ons_square_slope, mul_zero]

theorem verify_ons_square_slope_negative : deriv (fun u : ℝ => u^2) (-1) = -2 := by
  rw [ons_square_slope]
  norm_num

theorem verify_ons_square_model_left (y : ℝ) :
    (-1:ℝ)^2 - y^2 ≤ deriv (fun u : ℝ => u^2) (-1) * (-1-y) -
      (1/2:ℝ)/2 * (deriv (fun u : ℝ => u^2) (-1) * (-1-y))^2 :=
  ons_square_model (-1) y (by constructor <;> norm_num)

theorem verify_ons_square_model_right (y : ℝ) :
    (1:ℝ)^2 - y^2 ≤ deriv (fun u : ℝ => u^2) 1 * (1-y) -
      (1/2:ℝ)/2 * (deriv (fun u : ℝ => u^2) 1 * (1-y))^2 :=
  ons_square_model 1 y (by constructor <;> norm_num)

theorem verify_ons_square_curvature_positive : 0 < deriv (deriv (fun u : ℝ => u^2)) 0 := by
  rw [ons_square_curvature]
  norm_num

theorem verify_ons_square_curvature_half : deriv (deriv (fun u : ℝ => u^2)) 0 / 2 = 1 := by
  rw [ons_square_curvature]
  norm_num

theorem verify_ons_increment_ne_hessian_entry :
    onsIncrement (1/2) (WithLp.toLp 2 (fun _ : Fin 1 => deriv (fun u : ℝ => u^2) 0)) 0 0 = 0 :=
  ons_increment_ne_hessian.1

theorem verify_ons_increment_ne_hessian_different :
    onsIncrement (1/2) (WithLp.toLp 2 (fun _ : Fin 1 => deriv (fun u : ℝ => u^2) 0)) 0 0 ≠
      deriv (deriv (fun u : ℝ => u^2)) 0 :=
  ons_increment_ne_hessian.2

end Tests.OnlineNewtonComparisonCanary
