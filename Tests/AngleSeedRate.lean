import BanditRLProof.RL.AngleSeedRate
import Tests.AngleSeedMeasurable
import Tests.AngleSeedIntegrable
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleSeedRateCanary

open BanditRLProof.RL.AngularLower Tests.AngleSeedMeasurableCanary Tests.AngleSeedIntegrableCanary

theorem odd_seeded (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    3/20 ≤ ∫ θ, ∫ x, angleRisk (fun _ _ => x) θ 1 ∂ν ∂angularPrior 1 := by
  simpa using random_angle_rate 3 1 (by decide) (by decide) (by norm_num)
    ν (fun x => fun _ _ => x) (fun _ => by fun_prop)

theorem first_book_horizon (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (A : ℝ → List Bool → Fin 32 → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h)) :
    64*Real.sqrt 256/2500 ≤ (∫ θ, ∫ ω, angleRisk (A ω) θ 256 ∂ν ∂angularPrior 32) := by
  simpa using random_angle_book_constant 64 256 (by decide) (by norm_num) ν A ha

theorem above_threshold (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (A : ℝ → List Bool → Fin 34 → ℝ) (ha : ∀ h, Measurable (fun ω => A ω h)) :
    68*Real.sqrt 289/2500 ≤ (∫ θ, ∫ ω, angleRisk (A ω) θ 289 ∂ν ∂angularPrior 34) := by
  simpa using random_angle_book_constant 68 289 (by decide) (by norm_num) ν A ha

end Tests.AngleSeedRateCanary
