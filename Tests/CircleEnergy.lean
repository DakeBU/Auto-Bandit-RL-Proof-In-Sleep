import BanditRLProof.RL.CircleEnergy
import Tests.CircleGeometry
import Tests.CircleSign
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleEnergyCanary

open BanditRLProof.RL.AngularLower Tests.CircleGeometryCanary Tests.CircleSignCanary

theorem outside_jump_total (v s : ℝ) :
    BanditRLProof.FixedRegression.signMass 1 true * (s + scoreJump 1 v true)^2 +
      BanditRLProof.FixedRegression.signMass 1 false * (s + scoreJump 1 v false)^2 = binaryEnergy 1 s v :=
  jump_square _ _ _

theorem fair_cost :
    BanditRLProof.FixedRegression.signMass 0 true * (0 + scoreJump 0 (1/2) true)^2 +
      BanditRLProof.FixedRegression.signMass 0 false * (0 + scoreJump 0 (1/2) false)^2 = 1/4 := by
  rw [jump_square]
  norm_num [binaryEnergy]

theorem triple_gap (a θ s : Fin 3 → ℝ) :
    let u := circleMean a θ
    let v := fun j => Real.sin (a j - θ j)/6
    9*(BanditRLProof.FixedRegression.signMass u true * (∑ j, (s j + scoreJump u (v j) true)^2) +
      BanditRLProof.FixedRegression.signMass u false * (∑ j, (s j + scoreJump u (v j) false)^2) - ∑ j, (s j)^2) ≤
      4*(1/2-u) := by
  have h := circle_jump_budget (m:=3) (by decide) a θ s
  norm_num at h ⊢
  exact h

end Tests.CircleEnergyCanary
