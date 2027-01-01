import BanditRLProof.RL.CircleHistory

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Vary the parameter angles while holding each observed history fixed.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def angularScore {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) : List Bool → Fin m → ℝ
  | [] => fun _ => 0
  | b :: h => fun j => angularScore A θ h j +
      scoreJump (circleMean (A h) θ) (Real.sin (A h j - θ j)/(2*m)) b

theorem continuous_circle {m : ℕ} (a : Fin m → ℝ) : Continuous (circleMean a) := by
  unfold circleMean
  fun_prop

theorem angular_mass_continuous {m : ℕ} (A : List Bool → Fin m → ℝ) (h : List Bool) :
    Continuous (fun θ => angularMass A θ h) := by
  induction h with
  | nil => simp only [angularMass]; exact continuous_const
  | cons b h ih =>
    simp only [angularMass]
    apply ih.mul
    have hc := continuous_circle (A h)
    cases b <;> simp only [BanditRLProof.FixedRegression.signMass, Bool.false_eq_true, if_false, if_true] <;> fun_prop

theorem angular_score_continuous {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (h : List Bool) (j : Fin m) : Continuous (fun θ => angularScore A θ h j) := by
  induction h with
  | nil => simp only [angularScore]; exact continuous_const
  | cons b h ih =>
    simp only [angularScore]
    apply ih.add
    have hc := continuous_circle (A h)
    have hlo (θ : Fin m → ℝ) : 1 + circleMean (A h) θ ≠ 0 := by
      have t := (abs_le.mp (circle_mean_abs hm (A h) θ)).1
      linarith
    have hhi (θ : Fin m → ℝ) : 1 - circleMean (A h) θ ≠ 0 := by
      have t := (abs_le.mp (circle_mean_abs hm (A h) θ)).2
      linarith
    cases b
    · simp only [scoreJump, Bool.false_eq_true, if_false]
      exact Continuous.div (by fun_prop) (continuous_const.sub hc) hhi
    · simp only [scoreJump, if_true]
      exact Continuous.div (by fun_prop) (continuous_const.add hc) hlo

end BanditRLProof.RL.AngularLower
