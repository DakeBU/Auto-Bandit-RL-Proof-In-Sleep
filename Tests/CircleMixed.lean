import BanditRLProof.RL.CircleMixed
import Tests.CircleGap
import Tests.CircleScoreEnergy
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleMixedCanary

open BanditRLProof.RL.AngularLower Tests.CircleGapCanary Tests.CircleScoreEnergyCanary

theorem initial_mixed (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    angularMixed A θ 0 = 0 := by simp [angularMixed, angularScore]

theorem mixed_step_continuity (A : List Bool → Fin 1 → ℝ) :
    Continuous (fun θ => angularMixed A θ 5) := mixed_continuous (by decide) A 5

theorem negative_scale (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) (n : ℕ) :
    -2*angularMixed A θ n ≤ angularSpread A θ n + angularInfo A θ n := by
  have h := angular_mixed_le (m:=1) (by decide) A θ n (-1)
  norm_num at h
  linarith only [h]

end Tests.CircleMixedCanary
