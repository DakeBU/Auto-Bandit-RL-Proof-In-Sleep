import BanditRLProof.OnlineWalkSlope

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Appendix A.14, pp. 50–51.
Sum the contributions of all coordinates and relate the mean absolute positions of three consecutive walk lengths.
-/

open Finset BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineLower

theorem walk_absolute_contribution (n : ℕ) (i : Fin (n+1)) :
    cubeMean (n+1) (fun w => signedOutcome (w i) * walkSlope (walkSum w)) =
      walkAbs (n+2) - walkAbs n := by
  simp_rw [walk_slope_identity]
  rw [walk_absolute_step (n+1),← walk_absolute_remove n i]
  unfold cubeMean
  rw [Finset.sum_sub_distrib,sub_div]

theorem walk_absolute_recurrence (n : ℕ) :
    walkAbs (n+1) = ((n:ℝ)+1) * (walkAbs (n+2) - walkAbs n) := by
  have he : walkAbs (n+1) =
      ∑ i : Fin (n+1), cubeMean (n+1)
        (fun w => signedOutcome (w i) * walkSlope (walkSum w)) := by
    unfold walkAbs cubeMean
    rw [← Finset.sum_div,Finset.sum_comm (s := Finset.univ (α := Fin (n+1)))]
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    rw [← Finset.sum_mul]
    change |walkSum w| = walkSum w * walkSlope (walkSum w)
    obtain ⟨z,hz⟩ := walk_lattice _ w
    rw [hz,walk_slope_lattice]
  rw [he]
  simp [walk_absolute_contribution,mul_sub]

theorem walk_absolute_nonneg (n : ℕ) :
    0 ≤ walkAbs n := by
  unfold walkAbs cubeMean
  positivity

theorem walk_absolute_monotone (n : ℕ) :
    walkAbs n ≤ walkAbs (n+1) := by
  rw [walk_absolute_step]
  unfold walkAbs cubeMean
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro w _
  have he := abs_add_le (walkSum w+1) (walkSum w-1)
  rw [show walkSum w+1+(walkSum w-1) = 2*walkSum w by ring,abs_mul] at he
  norm_num at he
  linarith

theorem walk_absolute_initial :
    walkAbs 0 = 0 ∧ walkAbs 1 = 1 := by
  constructor
  · simp [walkAbs,cubeMean,walkSum]
  · rw [walk_absolute_step 0]
    norm_num [cubeMean,walkSum]

end BanditRL.OnlineLower
