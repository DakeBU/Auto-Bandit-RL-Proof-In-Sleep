import BanditRLProof.RL.AngleSeedIntegrable
import Tests.AngleSeedMeasurable
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleSeedIntegrableCanary

open BanditRLProof.RL.AngularLower Tests.AngleSeedMeasurableCanary

theorem seeded_fixed (ν : Measure ℝ) [IsProbabilityMeasure ν] (θ : Fin 1 → ℝ) :
    Integrable (fun x => angleRisk (fun _ _ => x) θ 3) ν :=
  seed_risk_integrable (by decide) ν (fun x => fun _ _ => x) (fun _ => by fun_prop) θ 3

theorem seeded_joint (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun z : ℝ × (Fin 1 → ℝ) => angleRisk (fun _ _ => z.1) z.2 3)
      (ν.prod (angularPrior 1)) :=
  joint_risk_integrable (by decide) ν (fun x => fun _ _ => x) (fun _ => by fun_prop) 3

theorem seeded_prior (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Integrable (fun θ => ∫ x, angleRisk (fun _ _ => x) θ 3 ∂ν) (angularPrior 1) :=
  seed_average_integrable (by decide) ν (fun x => fun _ _ => x) (fun _ => by fun_prop) 3

theorem first_with_seed (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    (∫ θ, ∫ x, angleRisk (fun _ _ => x) θ 1 ∂ν ∂angularPrior 1) = 1/2 := by
  rw [risk_order (m:=1) (by decide) ν (fun x => fun _ _ => x) (fun _ => by fun_prop)]
  have hh (x : ℝ) : (∫ θ, angleRisk (fun _ _ => x) θ 1 ∂angularPrior 1) = 1/2 := by
    have h := averaged_alignment (m:=1) (by decide) (fun _ _ => x) 0
    simp [angularMixed,angularScore] at h
    simp [angle_integrated]
    linarith only [h]
  simp_rw [hh]
  simp

end Tests.AngleSeedIntegrableCanary
