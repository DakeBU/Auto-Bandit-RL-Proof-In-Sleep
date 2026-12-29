import BanditRLProof.RL.CircleScoreEnergy

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Bound the interaction between the score and the tangent component.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def angularMixed {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ h : List.Vector Bool t, ∑ j,
    Real.sin (A h.toList j - θ j) * (angularMass A θ h.toList * angularScore A θ h.toList j)

theorem mixed_continuous {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t : ℕ) :
    Continuous (fun θ => angularMixed A θ t) := by
  unfold angularMixed
  refine continuous_finset_sum _ fun h _ => continuous_finset_sum _ fun j _ => ?_
  exact Continuous.mul (by fun_prop)
    ((angular_mass_continuous _ _).mul (angular_score_continuous hm A h.toList j))

theorem angular_mixed_le {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) (b : ℝ) :
    2*b*m*angularMixed A θ t ≤ b^2*angularSpread A θ t + (m:ℝ)^2*angularInfo A θ t := by
  unfold angularMixed angularSpread angularInfo
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun h _ => ?_
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have hh := mul_le_mul_of_nonneg_left (weighted_mixed_term b m (Real.sin (A h.toList j - θ j))
    (angularScore A θ h.toList j)) (angular_mass_pos hm A θ h.toList).le
  linarith only [hh]

end BanditRLProof.RL.AngularLower
