import BanditRLProof.RL.AngularMoments
import Tests.BinaryScoreEnergy
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.AngularMomentsCanary

open BanditRLProof.RL.AngularLower Tests.BinaryScoreEnergyCanary

theorem constant_angle (a : ℝ) :
    (∫ z in (0:ℝ)..(2*Real.pi), Real.cos (a-z) * 1) = 0 := by
  have h := angular_transfer (fun _ => 1) (fun _ => 0) a
    (fun z => hasDerivAt_const z 1) continuous_const rfl
  simpa using h

theorem cosine_density (a : ℝ) :
    (∫ z in (0:ℝ)..(2*Real.pi), Real.cos (a-z) * Real.cos z) =
    ∫ z in (0:ℝ)..(2*Real.pi), Real.sin (a-z) * (-Real.sin z) := by
  exact angular_transfer Real.cos (fun z => -Real.sin z) a Real.hasDerivAt_cos
    (by fun_prop) (by rw [Real.cos_two_pi,Real.cos_zero])

theorem matching_square (b s : ℝ) :
    2*b*s*(s*b) = b^2*s^2+s^2*b^2 := by ring

theorem mixed_sign : 2*(3:ℝ)*(-2)*(4*5) ≤ 3^2*4^2+(-2)^2*5^2 :=
  weighted_mixed_term 3 (-2) 4 5

theorem two_updates : 3*(1:ℝ)*2 ≤ 4*∑ _i ∈ range 2, (3/4:ℝ) := by
  have h := energy_prefix 1 2 (fun _ => 3/4) (fun i => (i:ℝ)) (by simp)
    (fun i _ => by push_cast; linarith)
  simpa using h

end Tests.AngularMomentsCanary
