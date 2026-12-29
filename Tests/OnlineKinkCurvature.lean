import BanditRLProof.OnlineKinkCurvature
import Tests.OnlineHalfSquare
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineKinkCurvatureCanary

open BanditRL.OnlineConvex Tests.OnlineHalfSquareCanary

theorem zero_kink :
    ¬ DifferentiableAt ℝ (fun z : ℝ => |z|+z^2) 0 :=
  fun h => (kink_exact 0).mp h rfl

theorem positive_smooth :
    DifferentiableAt ℝ (fun z : ℝ => |z|+z^2) 2 :=
  (kink_exact 2).mpr (by norm_num)

theorem negative_smooth :
    DifferentiableAt ℝ (fun z : ℝ => |z|+z^2) (-1) :=
  (kink_exact (-1)).mpr (by norm_num)

theorem abs_midpoint :
    ¬ normCurvature (fun z : ℝ => ‖z‖) (fun z => ((|z| : ℝ) : EReal)) univ 1 := by
  intro h
  have hc := (curvature_real_iff h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1).mp h
    0 (mem_univ _) 2 (mem_univ _) (1/2) (by norm_num) (by norm_num)
  norm_num [Real.norm_eq_abs] at hc

theorem midpoint_sharp :
    normCurvature (fun z : ℝ => ‖z‖) (fun z => ((|z|+z^2 : ℝ) : EReal)) univ 2 ∧
      |(1:ℝ)| + 1^2 = (|0| + 0^2)/2 + (|2| + 2^2)/2 - 2/2 * (1/2) * (1/2) * ‖(0:ℝ)-2‖^2 := by
  exact ⟨example_4_5,by norm_num⟩

end Tests.OnlineKinkCurvatureCanary
