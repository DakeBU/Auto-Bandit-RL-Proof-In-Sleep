import BanditRLProof.RL.CircleSlices
import Tests.CirclePrior
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.CircleSlicesCanary

open BanditRLProof.RL.AngularLower Tests.CirclePriorCanary

theorem second_slice (f : (Fin 2 → ℝ) → ℝ) (hf : Continuous f) :
    (∫ θ, f θ ∂angularPrior 2) =
      ∫ y, (∫ z, f ((1:Fin 2).insertNth (α := fun _ => ℝ) z y) ∂circleLaw) ∂angularPrior 1 :=
  angular_slice (m:=1) 1 f hf

theorem mean_free_coordinate (i : Fin 2) (f : ℝ → ℝ) (hc : Continuous f)
    (h : (∫ z in (0:ℝ)..2*Real.pi, f z) = 0) :
    (∫ θ, f (θ i) ∂angularPrior 2) = 0 := by
  have H := angular_substitute i (fun θ => f (θ i)) (fun _ => 0)
    (hc.comp (continuous_apply i)) continuous_const (fun θ => by simp [h])
  simpa using H

end Tests.CircleSlicesCanary
