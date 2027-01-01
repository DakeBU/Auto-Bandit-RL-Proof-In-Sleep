import BanditRLProof.RL.CircleGap

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Sum the conditional score contributions one round at a time.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

def angularInfo {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) (t : ℕ) : ℝ :=
  ∑ h : List.Vector Bool t, angularMass A θ h.toList *
    ∑ j, (angularScore A θ h.toList j)^2

theorem angular_info_start {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ) :
    angularInfo A θ 0 = 0 := by
  simp [angularInfo, angularScore]

theorem angular_info_step {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) :
    3*m*(angularInfo A θ (t+1) - angularInfo A θ t) ≤ 4*angularGap A θ t := by
  unfold angularInfo angularGap
  rw [BanditRL.OnlineLearning.GuessingLower.sum_vectors_succ t
      (fun h => angularMass A θ h * ∑ j, (angularScore A θ h j)^2),← sum_sub_distrib,
    mul_sum,mul_sum]
  refine sum_le_sum fun h _ => ?_
  have hi := mul_le_mul_of_nonneg_left (circle_jump_budget hm (A h.toList) θ
    (angularScore A θ h.toList)) (angular_mass_pos hm A θ h.toList).le
  dsimp only at hi
  simp only [angularMass,angularScore]
  linarith only [hi]

theorem info_continuous {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t : ℕ) :
    Continuous (fun θ => angularInfo A θ t) := by
  unfold angularInfo
  refine continuous_finset_sum _ fun h _ => ?_
  refine (angular_mass_continuous _ _).mul (continuous_finset_sum _ fun j _ => ?_)
  exact (angular_score_continuous hm A h.toList j).pow 2

theorem angular_info_prefix {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (t : ℕ) :
    3*m*angularInfo A θ t ≤ 4*∑ i ∈ range t, angularGap A θ i := by
  exact energy_prefix m t (angularGap A θ) (angularInfo A θ)
    (angular_info_start A θ) fun i _ => angular_info_step hm A θ i

end BanditRLProof.RL.AngularLower
