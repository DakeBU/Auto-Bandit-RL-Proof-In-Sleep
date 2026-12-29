import BanditRLProof.RL.CircleTransport
import Tests.CircleHistory
import Tests.CircleContinuity
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleTransportCanary

open BanditRLProof.RL.AngularLower Tests.CircleHistoryCanary Tests.CircleContinuityCanary

theorem both_endpoints (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    angularMass A (Function.update θ 1 (2*Real.pi)) [true,false] =
      angularMass A (Function.update θ 1 0) [true,false] :=
  angular_mass_ends _ _ _ _

theorem first_derivative_positive (θ : Fin 1 → ℝ) :
    HasDerivAt (fun z => angularMass (fun _ _ => Real.pi/2) (Function.update θ 0 z) [true])
      (1/4) 0 := by
  have h := angular_mass_derivative (by decide) (fun _ _ => Real.pi/2) θ [true] 0 0
  convert h using 1
  norm_num [angularMass, angularScore, BanditRLProof.FixedRegression.signMass, scoreJump, circleMean]

theorem test_history_transfer (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    (∫ z in (0:ℝ)..(2*Real.pi), Real.cos (A [false] 0-z)*
      angularMass A (Function.update θ 0 z) [false]) =
    ∫ z in (0:ℝ)..(2*Real.pi), Real.sin (A [false] 0-z)*
      (angularMass A (Function.update θ 0 z) [false]*angularScore A (Function.update θ 0 z) [false] 0) :=
  history_transfer (by decide) A θ [false] 0

end Tests.CircleTransportCanary
