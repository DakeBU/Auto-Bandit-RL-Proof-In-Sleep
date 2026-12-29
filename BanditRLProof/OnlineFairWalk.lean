import BanditRLProof.OnlineWalkRecurrence

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Appendix A.14, pp. 50–51.
Prove the equal-weight first-moment inequality used on page 51 by a consecutive-product bound. The general Appendix A.14 remains separate.
-/

open Finset BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineLower

theorem walk_absolute_product (n : ℕ) (h : 1 ≤ n) :
    ((n:ℝ)+1)/2 ≤ walkAbs n * walkAbs (n+1) := by
  induction n, h using Nat.le_induction with
  | base =>
    have he := walk_absolute_recurrence 0
    rw [walk_absolute_initial.1,walk_absolute_initial.2] at he
    rw [walk_absolute_initial.2]
    norm_num at he ⊢
    exact he.le
  | succ n hn ih =>
    have he := walk_absolute_recurrence n
    have hm := mul_le_mul_of_nonneg_right (walk_absolute_monotone n)
      (walk_absolute_nonneg (n+1))
    have hs : 1/2 ≤ walkAbs (n+1) * (walkAbs (n+2) - walkAbs n) := by
      apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ)+1 by positivity)
      calc
        _ ≤ walkAbs (n+1) * walkAbs (n+1) := by linarith only [ih,hm]
        _ = _ := by linear_combination (walkAbs (n+1)) * he
    push_cast
    linarith only [ih,hs]

theorem walk_absolute_square (n : ℕ) :
    (n:ℝ)/2 ≤ (walkAbs n)^2 := by
  match n with
  | 0 => norm_num [walk_absolute_initial.1]
  | 1 => norm_num [walk_absolute_initial.2]
  | j+2 =>
    have he := walk_absolute_product (j+1) (by omega)
    have hm := mul_le_mul_of_nonneg_right (walk_absolute_monotone (j+1))
      (walk_absolute_nonneg (j+2))
    push_cast at he ⊢
    linarith only [he,hm]

theorem walk_equal_weight_lower (n : ℕ) :
    Real.sqrt ((n:ℝ)/2) ≤ cubeMean n (fun w => |∑ i, signedOutcome (w i)|) := by
  exact (Real.sqrt_le_iff.mpr ⟨walk_absolute_nonneg n,walk_absolute_square n⟩)

end BanditRL.OnlineLower
