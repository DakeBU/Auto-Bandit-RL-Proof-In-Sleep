import BanditRLProof.RL.AnglePathRisk
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AnglePathRiskCanary

open BanditRLProof.RL.AngularLower

theorem before_sign (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) (b : Bool) :
    anglePathGap A θ [b] = 1/2 - circleMean (A []) θ := by simp [anglePathGap]

theorem two_steps (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    anglePathGap A θ [true,false] =
      1/2 - circleMean (A []) θ + (1/2 - circleMean (A [false]) θ) := by
  simp [anglePathGap]

theorem first_split (A : List Bool → Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    angleRisk A θ 1 = angleRisk A θ 0 + angularGap A θ 0 :=
  angle_risk_step A θ 0

theorem aligned_all (n : ℕ) (x : Fin 1 → ℝ) :
    angleRisk (fun _ => x) x n = 0 := by
  simp [angle_risk_sum, angularGap, circleMean]

theorem one_opposite :
    angleRisk (m:=1) (fun _ _ => Real.pi) (fun _ => 0) 1 = 1 := by
  simp [angle_risk_sum, angularGap, circleMean, angularMass]
  norm_num

theorem seven_rounds (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    angleRisk A θ 7 ∈ Set.Icc (0:ℝ) (7:ℝ) := by
  simpa using angle_risk_bounds (by decide) A θ 7

theorem integrable_risk (A : List Bool → Fin 3 → ℝ) (n : ℕ) :
    Integrable (fun θ => angleRisk A θ n) (angularPrior 3) :=
  angular_integrable (angle_risk_continuous A n)

end Tests.AnglePathRiskCanary
