import BanditRLProof.RL.CircleContinuity
import Tests.CircleHistory
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleContinuityCanary

open BanditRLProof.RL.AngularLower Tests.CircleHistoryCanary

theorem initial_score (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    angularScore A θ [] 0 = 0 := by rw [angularScore]

theorem rare_score :
    angularScore (fun _ _ => Real.pi/2) (fun _ : Fin 1 => 0) [false] 0 = -1/2 := by
  norm_num [angularScore, scoreJump, circleMean]

theorem probability_continuity (A : List Bool → Fin 2 → ℝ) :
    Continuous (fun θ => angularMass A θ [true,false]) :=
  angular_mass_continuous _ _

theorem score_continuity (A : List Bool → Fin 2 → ℝ) :
    Continuous (fun θ => angularScore A θ [false,true] 1) :=
  angular_score_continuous (by decide) _ _ _

theorem three_angles (a : Fin 3 → ℝ) :
    Continuous (fun θ : Fin 3 → ℝ => circleMean a θ) :=
  continuous_circle a

end Tests.CircleContinuityCanary
