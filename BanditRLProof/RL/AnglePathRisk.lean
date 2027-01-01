import BanditRLProof.RL.CircleAlignment
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Accumulate the expected gap over a finite path.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def anglePathGap {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) : List Bool → ℝ
  | [] => 0
  | _ :: h => anglePathGap A θ h + (1/2 - circleMean (A h) θ)

def angleRisk {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (n : ℕ) : ℝ :=
  ∑ h : List.Vector Bool n, angularMass A θ h.toList * anglePathGap A θ h.toList

theorem angle_risk_step {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (t : ℕ) :
    angleRisk A θ (t+1) = angleRisk A θ t + angularGap A θ t := by
  unfold angleRisk angularGap
  rw [BanditRL.OnlineLearning.GuessingLower.sum_vectors_succ t
    (fun h => angularMass A θ h * anglePathGap A θ h), ← sum_add_distrib]
  refine sum_congr rfl fun h _ => ?_
  simp only [anglePathGap]
  rw [← add_mul,angular_mass_split,mul_add]

theorem angle_risk_sum {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (n : ℕ) :
    angleRisk A θ n = ∑ i ∈ range n, angularGap A θ i := by
  induction n with
  | zero => simp [angleRisk,anglePathGap]
  | succ n ih => rw [angle_risk_step,ih,sum_range_succ]

theorem angle_risk_bounds {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (n : ℕ) : angleRisk A θ n ∈ Set.Icc (0:ℝ) (n:ℝ) := by
  rw [angle_risk_sum]
  constructor
  · exact sum_nonneg fun i _ => (angular_gap_range hm A θ i).1
  · calc
      _ ≤ ∑ _i ∈ range n, (1:ℝ) := sum_le_sum fun i _ => (angular_gap_range hm A θ i).2
      _ = _ := by simp

theorem angle_risk_continuous {m : ℕ} (A : List Bool → Fin m → ℝ) (n : ℕ) :
    Continuous (fun θ => angleRisk A θ n) := by
  simp_rw [angle_risk_sum]
  exact continuous_finset_sum _ fun i _ => gap_continuous A i

end BanditRLProof.RL.AngularLower
