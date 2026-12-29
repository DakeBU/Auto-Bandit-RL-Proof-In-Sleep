import BanditRLProof.RL.ActionTapeLaw
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.ActionTapeLawCanary

open BanditRLProof.RL.AngularLower

theorem empty_cube : seedCube 0 Set.univ = 1 := (seed_cube_probability 0).measure_univ

theorem double_slice (F : (Fin 2 → I) → ℝ) (h : Integrable F (seedCube 2)) :
    (∫ ω, F ω ∂seedCube 2) =
      ∫ y, (∫ z, F ((1:Fin 2).insertNth (α := fun _ => I) z y) ∂volume) ∂seedCube 1 :=
  seed_cube_slice (n:=1) 1 F h

theorem coordinate_swap (F G : (Fin 2 → I) → ℝ)
    (hF : Integrable F (seedCube 2)) (hG : Integrable G (seedCube 2))
    (he : ∀ ω, (∫ z, F (Function.update ω 0 z) ∂volume) =
      ∫ z, G (Function.update ω 0 z) ∂volume) :
    (∫ ω, F ω ∂seedCube 2) = ∫ ω, G ω ∂seedCube 2 :=
  seed_cube_replace (n:=1) 0 F G hF hG he

end Tests.ActionTapeLawCanary
