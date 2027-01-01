import BanditRLProof.RL.LinearRiskIntegrable
import Tests.LinearSeedRisk
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearRiskIntegrableCanary

open BanditRLProof.RL.AngularLower Tests.LinearSeedRiskCanary

theorem one_seed_integral (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 3) (θ : Fin 1 → ℝ) :
    let w := pairWeight 3 θ
    Integrable (fun ω => vectorRisk 3 (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 3)) 2) ν :=
  vector_seed_integrable 3 (by decide) ν X hX hx _ ⟨θ,rfl⟩ 2

theorem at_half (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 3) :
    Integrable (fun w => ∫ ω, vectorRisk 3 (X ω) w (1/2) 5 ∂ν) (pairPrior 3) :=
  vector_average_integrable 3 (by decide) ν X hX hx 5

theorem at_sup (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 3) :
    Integrable (fun w => ∫ ω, vectorRisk 3 (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 3)) 5 ∂ν) (pairPrior 3) :=
  vector_true_integrable 3 (by decide) ν X hX hx 5

end Tests.LinearRiskIntegrableCanary
