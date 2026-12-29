import BanditRLProof.RL.LinearSeedRisk
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearSeedRiskCanary

open BanditRLProof.RL.AngularLower

theorem fixed_dot (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h)) :
    Measurable (fun z : ℝ × (Fin 3 → ℝ) => z.2 ⬝ᵥ X z.1 []) :=
  seed_dot 3 X hX []

theorem measurable_pair_history (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h)) :
    Measurable (fun z : ℝ × (Fin 3 → ℝ) => vectorMass 3 (X z.1) z.2 [false,true]) :=
  seed_vector_mass 3 X hX _

theorem plain_pay (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h)) :
    Measurable (fun z : ℝ × (Fin 3 → ℝ) => vectorPay 3 (X z.1) z.2 [true]) :=
  seed_vector_pay 3 X hX _

theorem negative_comparator (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h)) :
    Measurable (fun z : ℝ × (Fin 3 → ℝ) => vectorRisk 3 (X z.1) z.2 (-2) 1) :=
  seed_vector_risk 3 X hX _ _

theorem empty_average (ν : Measure ℝ) [IsProbabilityMeasure ν] (X : ℝ → List Bool → Fin 3 → ℝ)
    (hX : ∀ h, Measurable (fun ω => X ω h)) :
    Measurable (fun w => ∫ ω, vectorRisk 3 (X ω) w (1/2) 0 ∂ν) :=
  vector_mean_measurable 3 ν X hX 0

end Tests.LinearSeedRiskCanary
