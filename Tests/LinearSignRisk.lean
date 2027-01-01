import BanditRLProof.RL.LinearSignRisk
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearSignRiskCanary

open BanditRLProof.RL.AngularLower

theorem mass_same (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) (h : List Bool) :
    vectorMass 5 (fun k => pairVector 5 (A k)) (pairWeight 5 θ) h = angularMass A θ h :=
  vector_mass_angle 5 _ A (fun _ => rfl) θ h

theorem pay_uses_older (X : List Bool → Fin 3 → ℝ) (w : Fin 3 → ℝ) :
    vectorPay 3 X w [false,true] = w ⬝ᵥ X [] + w ⬝ᵥ X [true] := by
  simp [vectorPay]

theorem gap_two (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    1 - vectorPay 2 (fun k => pairVector 2 (A k)) (pairWeight 2 θ) [true,false] =
      anglePathGap A θ [true,false] := by
  have h := vector_path_angle 2 (by decide) (fun k => pairVector 2 (A k)) A
    (fun _ => rfl) θ [true,false]
  norm_num at h
  exact h

theorem same_risk (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    vectorRisk 3 (fun k => pairVector 3 (A k)) (pairWeight 3 θ) (1/2) 7 =
      angleRisk A θ 7 := vector_risk_angle 3 (by decide) _ A (fun _ => rfl) θ _

end Tests.LinearSignRiskCanary
