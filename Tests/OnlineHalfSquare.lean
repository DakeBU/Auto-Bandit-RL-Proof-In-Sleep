import BanditRLProof.OnlineHalfSquare
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineHalfSquareCanary

open BanditRL.OnlineConvex

theorem gradient_of_three :
    gradient (fun z : ℝ => ‖z‖^2 / 2) 3 = 3 := by
  rw [half_square_gradient]
  rfl

theorem directional_nine :
    inner ℝ (fderiv ℝ (gradient (fun z : ℝ => ‖z‖^2 / 2)) 5 (-3)) (-3) = 9 := by
  rw [half_square_hessian]
  norm_num

theorem plane_direction (x d : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (gradient (fun z => ‖z‖^2 / 2 : EuclideanSpace ℝ (Fin 2) → ℝ)) x d = d := by
  rw [half_square_gradient,fderiv_id]
  rfl

theorem scalar_excess :
    ¬ normCurvature (fun z : ℝ => ‖z‖) (fun z => ((‖z‖^2 / 2 : ℝ) : EReal)) univ 2 := by
  intro h
  exact (by norm_num : ¬ (2:ℝ) ≤ 1) (half_square_limit h)

theorem unit_in_zero :
    normCurvature (fun z : EuclideanSpace ℝ (Fin 0) => ‖z‖)
      (fun z => ((‖z‖^2 / 2 : ℝ) : EReal)) univ 1 := example_4_4

theorem more_in_zero :
    normCurvature (fun z : EuclideanSpace ℝ (Fin 0) => ‖z‖)
      (fun z => ((‖z‖^2 / 2 : ℝ) : EReal)) univ 8 := by
  obtain ⟨hp,hf,_,hd,hv,_⟩ := unit_in_zero
  apply (curvature_real_iff hp hf (by norm_num) hd hv).mpr
  intro x _ y _ a _ _
  rw [Subsingleton.elim x 0,Subsingleton.elim y 0]
  simp

end Tests.OnlineHalfSquareCanary
