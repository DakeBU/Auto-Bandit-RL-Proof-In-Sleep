import BanditRLProof.RL.CircleSign
import Tests.CircleGeometry
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleSignCanary

open BanditRLProof.RL.AngularLower Tests.CircleGeometryCanary

theorem left_sign : 0 < BanditRLProof.FixedRegression.signMass (-1/2) true :=
  sign_chance_pos _ (by norm_num) _

theorem signed_mean (a θ : Fin 1 → ℝ) :
    BanditRLProof.FixedRegression.signMass (circleMean a θ) true - BanditRLProof.FixedRegression.signMass (circleMean a θ) false = circleMean a θ :=
  (sign_chance_law _).2

theorem rare_weight : BanditRLProof.FixedRegression.signMass (1/2) false = 1/4 := by norm_num [BanditRLProof.FixedRegression.signMass]

theorem outside_signed_range : BanditRLProof.FixedRegression.signMass 2 false < 0 := by norm_num [BanditRLProof.FixedRegression.signMass]

theorem at_zero_density (s : ℝ) :
    HasDerivAt (fun z : ℝ => (0:ℝ) * BanditRLProof.FixedRegression.signMass z true) 0 0 := by
  have hp : HasDerivAt (fun _ : ℝ => (0:ℝ)) (0*s) 0 := by simpa using (hasDerivAt_const (0:ℝ) (0:ℝ))
  have h := weighted_chance_derivative (fun _ => 0) (fun x => x) 0 s 1 true hp
    (hasDerivAt_id' 0) (by norm_num)
  rw [zero_mul,zero_mul] at h
  exact h

theorem centered_boundary (v s : ℝ) :
    BanditRLProof.FixedRegression.signMass (1/2) true * (s + scoreJump (1/2) v true) +
      BanditRLProof.FixedRegression.signMass (1/2) false * (s + scoreJump (1/2) v false) = s :=
  jump_center _ _ _ (by norm_num)

end Tests.CircleSignCanary
