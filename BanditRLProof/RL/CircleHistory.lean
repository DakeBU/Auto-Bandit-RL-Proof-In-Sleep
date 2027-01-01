import BanditRLProof.RL.CircleEnergy
import BanditRLProof.OnlineGuessingLogLower
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Normalize the probability of every finite sign history for a fixed rule.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def angularMass {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) : List Bool → ℝ
  | [] => 1
  | b :: h => angularMass A θ h * BanditRLProof.FixedRegression.signMass (circleMean (A h) θ) b

theorem angular_mass_pos {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) : 0 < angularMass A θ h := by
  induction h with
  | nil => simp [angularMass]
  | cons b h ih =>
    rw [angularMass]
    exact mul_pos ih (sign_chance_pos _ (circle_mean_abs hm (A h) θ) b)

theorem angular_mass_split {m : ℕ} (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) :
    angularMass A θ (false :: h) + angularMass A θ (true :: h) = angularMass A θ h := by
  rw [angularMass, angularMass, ← mul_add, add_comm (BanditRLProof.FixedRegression.signMass _ false),
    (sign_chance_law _).1, mul_one]

theorem angular_mass_one {m : ℕ} (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) :
    ∑ h : List.Vector Bool t, angularMass A θ h.toList = 1 := by
  induction t with
  | zero => simp [angularMass]
  | succ t ih =>
    rw [BanditRL.OnlineLearning.GuessingLower.sum_vectors_succ]
    simpa only [angular_mass_split] using ih

theorem angular_distribution {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) :
    BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool t))
      (fun h => angularMass A θ h.toList) := by
  exact ⟨fun h _ => (angular_mass_pos hm A θ h.toList).le, angular_mass_one A θ t⟩

end BanditRLProof.RL.AngularLower
