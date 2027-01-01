import BanditRLProof.RL.CircleScoreEnergy
import Tests.CircleGap
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleScoreEnergyCanary

open BanditRLProof.RL.AngularLower Tests.CircleGapCanary

theorem initial_info_zero (A : List Bool → Fin 0 → ℝ) (θ : Fin 0 → ℝ) :
    angularInfo A θ 0 = 0 := angular_info_start _ _

theorem perpendicular_info :
    angularInfo (fun _ _ => Real.pi/2) (fun _ : Fin 1 => 0) 1 = 1/4 := by
  unfold angularInfo
  rw [BanditRL.OnlineLearning.GuessingLower.sum_vectors_succ 0
    (fun h => angularMass (fun _ _ => Real.pi/2) (fun _ : Fin 1 => 0) h *
       ∑ j, (angularScore (fun _ _ => Real.pi/2) (fun _ : Fin 1 => 0) h j)^2)]
  norm_num [angularMass, angularScore, circleMean, BanditRLProof.FixedRegression.signMass, scoreJump]

theorem first_step (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    3 * angularInfo A θ 1 ≤ 4 * angularGap A θ 0 := by
  simpa [angular_info_start] using angular_info_step (m:=1) (by decide) A θ 0

theorem step_continuity (A : List Bool → Fin 2 → ℝ) :
    Continuous (fun θ => angularInfo A θ 2) := info_continuous (by decide) _ _

theorem prefix_energy_three (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    3*(2:ℕ)*angularInfo A θ 3 ≤ 4*∑ i ∈ range 3, angularGap A θ i :=
  angular_info_prefix (m:=2) (by decide) _ _ _

end Tests.CircleScoreEnergyCanary
