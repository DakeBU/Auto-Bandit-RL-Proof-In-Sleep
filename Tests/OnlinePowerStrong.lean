import BanditRLProof.OnlinePowerStrong

namespace Tests.OnlinePowerStrongCanary

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex
open scoped ENNReal

local notation "GradPlane" => EuclideanSpace ℝ (Fin 2)

theorem curvature_at_one :
    normCurvature (coordLp (ι := Fin 2) 1)
      (fun x => ((coordLp 1 x ^ 2 / 2 : ℝ) : EReal)) Set.univ 0 := by
  simpa using coord_square_curvature (ι := Fin 2) (le_refl (1:ℝ)) (by norm_num)

theorem curvature_at_three_halves :
    normCurvature (coordLp (ι := Fin 2) (ENNReal.ofReal (3/2)))
      (fun x => ((coordLp (ENNReal.ofReal (3/2)) x ^ 2 / 2 : ℝ) : EReal)) Set.univ (1/2) := by
  convert coord_square_curvature (ι := Fin 2)
    (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num) using 1
  norm_num

theorem smooth_at_origin :
    DifferentiableAt ℝ (fun x : GradPlane => coordLp (ENNReal.ofReal (3/2)) x ^ 2 / 2) 0 :=
  coord_square_differentiable (by norm_num : (1:ℝ) < 3/2) (by norm_num) 0

theorem empty_gradient :
    Differentiable ℝ (fun x : EuclideanSpace ℝ (Fin 0) => coordLp 2 x ^ 2 / 2) := by
  simpa using coord_square_differentiable (ι := Fin 0)
    (by norm_num : (1:ℝ) < 2) le_rfl

theorem signed_gradient (x y : GradPlane) :
    coordLp (ENNReal.ofReal (3/2)) y ^ 2 / 2 ≥ coordLp (ENNReal.ofReal (3/2)) x ^ 2 / 2 +
      inner ℝ (gradient (fun u : GradPlane => coordLp (ENNReal.ofReal (3/2)) u ^ 2 / 2) x)
        (y-x) + coordLp (ENNReal.ofReal (3/2)) (x-y) ^ 2 / 4 := by
  linarith only [coord_power_gradient (by norm_num : (1:ℝ) < 3/2) (by norm_num) x y]

theorem euclidean_gradient (x y : GradPlane) :
    coordLp 2 y ^ 2 / 2 ≥ coordLp 2 x ^ 2 / 2 +
      inner ℝ (gradient (fun u : GradPlane => coordLp 2 u ^ 2 / 2) x) (y-x) +
      (1/2) * coordLp 2 (x-y) ^ 2 := by
  simpa only [show (2:ℝ)-1=1 by norm_num,ENNReal.ofReal_ofNat] using
    coord_power_gradient (by norm_num : (1:ℝ) < 2) le_rfl x y

end Tests.OnlinePowerStrongCanary
