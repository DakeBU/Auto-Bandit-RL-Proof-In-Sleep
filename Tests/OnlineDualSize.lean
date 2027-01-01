import BanditRLProof.OnlineDualSize
import Mathlib.Analysis.InnerProductSpace.PiL2

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualSizeCanary

theorem scalar_euclidean (u : ℝ) :
    dualSize (fun x : ℝ => ‖x‖) u = |u| := euclidean_dual u

theorem zero_direction (p : ℝ → ℝ) (hp : normLaw p) :
    ∃ x, p x = 3 ∧ inner ℝ (0:ℝ) x = dualSize p 0 * p x :=
  (prescribed_radius hp 0 3 (by norm_num)).mpr (.inr inferInstance)

theorem singleton_radius :
    let E := EuclideanSpace ℝ (Fin 0)
    let p : E → ℝ := fun x => ‖x‖
    ¬ ∃ x, p x = 1 ∧ inner ℝ (0:E) x = dualSize p 0 * p x := by
  intro E p
  have hp : normLaw p :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  rw [prescribed_radius hp 0 1 zero_le_one]
  rintro (he | ⟨⟨x,y,hxy⟩⟩)
  · exact one_ne_zero he
  · exact hxy (Subsingleton.elim _ _)

end Tests.OnlineDualSizeCanary
