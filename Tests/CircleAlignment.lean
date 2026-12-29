import BanditRLProof.RL.CircleAlignment
import Tests.CirclePrior
import Tests.CircleSlices
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.CircleAlignmentCanary

open BanditRLProof.RL.AngularLower Tests.CirclePriorCanary Tests.CircleSlicesCanary

theorem one_coordinate (A : List Bool → Fin 1 → ℝ) (h : List Bool) :
    (∫ θ, Real.sin (A h 0 - θ 0) * (angularMass A θ h * angularScore A θ h 0) ∂angularPrior 1) =
    ∫ θ, Real.cos (A h 0 - θ 0) * angularMass A θ h ∂angularPrior 1 :=
  averaged_coordinate (by decide) A h 0

theorem selected_history (A : List Bool → Fin 2 → ℝ) :
    (∫ θ, ∑ j, Real.sin (A [true] j - θ j) *
      (angularMass A θ [true] * angularScore A θ [true] j) ∂angularPrior 2) =
    ∫ θ, ∑ j, Real.cos (A [true] j - θ j) * angularMass A θ [true] ∂angularPrior 2 :=
  averaged_history (by decide) A _

theorem initial_half (A : List Bool → Fin 2 → ℝ) :
    (∫ θ, angularGap A θ 0 ∂angularPrior 2) = 1/2 := by
  have h := averaged_alignment (m:=2) (by decide) A 0
  simp [angularMixed,angularScore] at h
  linarith only [h]

end Tests.CircleAlignmentCanary
