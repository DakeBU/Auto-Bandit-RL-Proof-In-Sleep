import BanditRLProof.RL.SignTesting
import BanditRLProof.RL.AngularRate
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Bound the mean of the sign observation and its derivatives on the product of circles.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def circleMean {m : ℕ} (a θ : Fin m → ℝ) : ℝ :=
  (∑ j, Real.cos (a j - θ j)) / (2*m)

theorem circle_mean_abs {m : ℕ} (hm : 0 < m) (a θ : Fin m → ℝ) :
    |circleMean a θ| ≤ 1/2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold circleMean
  rw [abs_div,abs_of_pos (show (0:ℝ) < 2*m by positivity)]
  apply (div_le_iff₀ (by positivity)).2
  calc
    _ ≤ ∑ j : Fin m, |Real.cos (a j - θ j)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, (1:ℝ) := sum_le_sum fun _ _ => Real.abs_cos_le_one _
    _ = _ := by simp

theorem circle_aligned {m : ℕ} (hm : 0 < m) (θ : Fin m → ℝ) :
    circleMean θ θ = 1/2 := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  unfold circleMean
  simp
  field_simp

theorem circle_tangent_budget {m : ℕ} (hm : 0 < m) (a θ : Fin m → ℝ) :
    ∑ j, Real.sin (a j - θ j)^2 ≤ 4*m*(1/2 - circleMean a θ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  refine le_trans (sum_le_sum (fun j _ => tangent_chord (Real.cos (a j - θ j))
    (Real.sin (a j - θ j)) (Real.cos_sq_add_sin_sq _))) ?_
  rw [← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold circleMean
  apply le_of_eq
  field_simp
  ring

theorem circle_coordinate_derivative {m : ℕ} (a θ : Fin m → ℝ) (j : Fin m) (x : ℝ) :
    HasDerivAt (fun z => circleMean a (Function.update θ j z))
      (Real.sin (a j - x)/(2*m)) x := by
  have expand : (fun z => circleMean a (Function.update θ j z)) =
      (fun z => ((∑ i ∈ univ.erase j, Real.cos (a i - θ i)) + Real.cos (a j - z))/(2*m)) := by
    funext z
    unfold circleMean
    rw [← sum_erase_add _ _ (mem_univ j), Function.update_self]
    congr 2
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (mem_erase.mp hi).1]
  rw [expand]
  have hd := ((hasDerivAt_id' x).const_sub (a j)).cos
  simpa using (hd.const_add (∑ i ∈ univ.erase j, Real.cos (a i - θ i))).div_const (2*(m:ℝ))

theorem circle_period_endpoints {m : ℕ} (a θ : Fin m → ℝ) (j : Fin m) :
    circleMean a (Function.update θ j (2*Real.pi)) = circleMean a (Function.update θ j 0) := by
  unfold circleMean
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : i = j
  · subst i
    simp [Real.cos_sub_two_pi]
  · simp [Function.update_of_ne h]

end BanditRLProof.RL.AngularLower
