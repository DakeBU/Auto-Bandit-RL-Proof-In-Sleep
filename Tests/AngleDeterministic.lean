import BanditRLProof.RL.AngleDeterministic
import Tests.AnglePathRisk
import Tests.AngleMoments
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleDeterministicCanary

open BanditRLProof.RL.AngularLower Tests.AnglePathRiskCanary Tests.AngleMomentsCanary

theorem first_average (A : List Bool → Fin 1 → ℝ) :
    (∫ θ, angleRisk A θ 1 ∂angularPrior 1) = 1/2 := by
  have h := averaged_alignment (by decide) A 0
  simp [angularMixed,angularScore] at h
  simp [angle_integrated]
  linarith only [h]

theorem odd_lower (A : List Bool → Fin 1 → ℝ) :
    3/20 ≤ (∫ θ, angleRisk A θ 1 ∂angularPrior 1) := by
  simpa using angle_model_rate 3 1 (by decide) (by decide) (by norm_num) A

theorem equality_boundary (A : List Bool → Fin 2 → ℝ) :
    4/20 ≤ (∫ θ, angleRisk A θ 1 ∂angularPrior 2) := by
  simpa using angle_model_rate 4 1 (by decide) (by decide) (by norm_num) A

theorem book_boundary (A : List Bool → Fin 32 → ℝ) :
    64*Real.sqrt 256/20 ≤ (∫ θ, angleRisk A θ 256 ∂angularPrior 32) := by
  simpa using angle_model_rate 64 256 (by decide) (by decide) (by norm_num) A

end Tests.AngleDeterministicCanary
