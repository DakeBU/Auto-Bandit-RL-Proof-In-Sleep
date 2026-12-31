import BanditRLProof.RL.LinearRiskBound
import Tests.LinearSeedRisk
import Tests.LinearRiskIntegrable
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearRiskBoundCanary

open BanditRLProof.RL.AngularLower Tests.LinearSeedRiskCanary Tests.LinearRiskIntegrableCanary

theorem no_signs (ν : Measure ℝ) (X : ℝ → List Bool → Fin 3 → ℝ) :
    (∫ w, ∫ ω, vectorRisk 3 (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 3)) 0 ∂ν ∂pairPrior 3) = 0 := by
  simp [vectorRisk,vectorPay]

theorem lift_equation (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h))
    (A : ℝ → List Bool → Fin 1 → ℝ) (ha : ∀ ω h, pairVector 3 (A ω h) = X ω h) :
    (∫ w, ∫ ω, vectorRisk 3 (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 3)) 1 ∂ν ∂pairPrior 3) =
      ∫ θ, ∫ ω, angleRisk (A ω) θ 1 ∂ν ∂angularPrior 1 :=
  vector_risk_change 3 (by decide) ν X hX A ha 1

theorem one_round_odd (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 3) :
    3/20 ≤ (∫ w, ∫ ω, vectorRisk 3 (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 3)) 1 ∂ν ∂pairPrior 3) := by
  simpa using vector_model_rate 3 (by decide) ν X hX hx 1 (by decide) (by norm_num)

theorem vector_boundary (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 64 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h)) (hx : ∀ ω h, X ω h ∈ pairChoices 64) :
    64*Real.sqrt 256/20 ≤ ∫ w, ∫ ω, vectorRisk 64 (X ω) w
      (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 64)) 256 ∂ν ∂pairPrior 64 := by
  simpa using vector_model_rate 64 (by decide) ν X hX hx 256 (by decide) (by norm_num)

end Tests.LinearRiskBoundCanary
