import BanditRLProof.RL.CirclePrior
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.CirclePriorCanary

open BanditRLProof.RL.AngularLower

theorem scalar_total : circleLaw Set.univ = 1 := circle_law_probability.measure_univ

theorem closed_arc_mass : circleLaw (Set.Icc 0 (2*Real.pi)) = 1 := circle_law_closed

theorem endpoint_atom : circleLaw {0} = 0 := by
  simp [circleLaw]

theorem normalization_test :
    (∫ z, Real.cos z ∂circleLaw) = (2*Real.pi)⁻¹ * ∫ z in (0:ℝ)..2*Real.pi, Real.cos z :=
  circle_law_integral _

theorem empty_product : angularPrior 0 Set.univ = 1 := (angular_probability 0).measure_univ

theorem three_box :
    ∀ᵐ θ ∂angularPrior 3, θ ∈ Set.univ.pi (fun _ => Set.Icc 0 (2*Real.pi)) :=
  angular_box_ae 3

theorem unbounded_on_line :
    Integrable (fun θ : Fin 2 → ℝ => (θ 1)^2) (angularPrior 2) :=
  angular_integrable (by fun_prop)

end Tests.CirclePriorCanary
