import BanditRLProof.OnlineDualInvolution
import Mathlib.Analysis.InnerProductSpace.PiL2

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualInvolutionCanary

theorem scaled_line (x : ℝ) :
    dualSize (dualSize (fun z : ℝ => 3 * ‖z‖)) x = 3 * ‖x‖ := by
  apply dual_involution
  refine ⟨fun z => by positivity,?_,?_,?_⟩
  · simp
  · intro a z
    change 3 * ‖a • z‖ = |a| * (3 * ‖z‖)
    rw [norm_smul,Real.norm_eq_abs]
    ring
  · intro u v
    linarith [norm_add_le u v]

theorem empty_coordinates (x : EuclideanSpace ℝ (Fin 0)) :
    dualSize (dualSize (fun z => ‖z‖)) x = 0 := by
  have hp : normLaw (fun z : EuclideanSpace ℝ (Fin 0) => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  rw [dual_involution hp,Subsingleton.elim x 0,norm_zero]

end Tests.OnlineDualInvolutionCanary
