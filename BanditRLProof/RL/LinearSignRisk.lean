import BanditRLProof.RL.AngleLegalParameter
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Compare the vector likelihood and path risk with the angular representation.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def vectorMass (d : ℕ) (X : List Bool → Fin d → ℝ) (w : Fin d → ℝ) : List Bool → ℝ
  | [] => 1
  | b :: h => vectorMass d X w h * BanditRLProof.FixedRegression.signMass (w ⬝ᵥ X h) b

def vectorPay (d : ℕ) (X : List Bool → Fin d → ℝ) (w : Fin d → ℝ) : List Bool → ℝ
  | [] => 0
  | _ :: h => vectorPay d X w h + w ⬝ᵥ X h

def vectorRisk (d : ℕ) (X : List Bool → Fin d → ℝ) (w : Fin d → ℝ) (c : ℝ) (n : ℕ) : ℝ :=
  ∑ h : List.Vector Bool n, vectorMass d X w h.toList * ((n:ℝ)*c - vectorPay d X w h.toList)

theorem vector_mass_angle (d : ℕ) (X : List Bool → Fin d → ℝ)
    (A : List Bool → Fin (d/2) → ℝ) (hX : ∀ h, pairVector d (A h) = X h)
    (θ : Fin (d/2) → ℝ) (h : List Bool) :
    vectorMass d X (pairWeight d θ) h = angularMass A θ h := by
  induction h with
  | nil => rfl
  | cons b h ih => rw [vectorMass,angularMass,ih,← hX h,pair_linear]

theorem vector_path_angle (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ)
    (A : List Bool → Fin (d/2) → ℝ) (hX : ∀ h, pairVector d (A h) = X h)
    (θ : Fin (d/2) → ℝ) (h : List Bool) :
    (h.length:ℝ)*(1/2) - vectorPay d X (pairWeight d θ) h = anglePathGap A θ h := by
  induction h with
  | nil => simp [vectorPay,anglePathGap]
  | cons b h ih =>
    have he := pair_separation d hd θ (A h)
    rw [(pair_top d hd θ).2.1,hX h] at he
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,vectorPay,anglePathGap,← ih,← he]
    ring

theorem vector_risk_angle (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ)
    (A : List Bool → Fin (d/2) → ℝ) (hX : ∀ h, pairVector d (A h) = X h)
    (θ : Fin (d/2) → ℝ) (n : ℕ) :
    vectorRisk d X (pairWeight d θ) (1/2) n = angleRisk A θ n := by
  unfold vectorRisk angleRisk
  apply sum_congr rfl
  intro h _
  have he := vector_path_angle d hd X A hX θ h.toList
  rw [show h.toList.length = n from h.2] at he
  rw [vector_mass_angle d X A hX θ,he]

end BanditRLProof.RL.AngularLower
