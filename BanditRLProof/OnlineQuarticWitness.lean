import BanditRLProof.OnlineQuarticRemainder

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Remark 7.28.
Check an admissible pointwise coefficient and show why it cannot be reused at every center.
-/

open Set Finset BanditRL.OnlineConvex
open scoped InnerProductSpace

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def quarticLocal (i : ℕ) (z : ℝ) : ℝ :=
  if i = 0 ∧ z = 0 then 7/8 else 1/4

theorem quartic_origin (y : ℝ) (hy : y ≤ 5/4) :
    quarticPair 0 0 + quarticFeedback 0 0 * y + (7/8)/2 * y^2 ≤ quarticPair 0 y := by
  have hn : 1/2 ≤ (y-2)^2 := by nlinarith [sq_nonneg (y-5/4)]
  nlinarith only [first_loss_remainder 0 y,mul_le_mul_of_nonneg_left hn (sq_nonneg y)]

theorem quartic_selected (i : ℕ) (x : ℝ) :
    0 < quarticLocal i x ∧ ∀ y ∈ Set.Icc (-1:ℝ) (5/4),
    quarticPair i x + quarticFeedback i x * (y-x) + quarticLocal i x / 2 * (x-y)^2 ≤ quarticPair i y := by
  refine ⟨by unfold quarticLocal; split <;> norm_num,fun y hy => ?_⟩
  unfold quarticLocal
  split
  · next h =>
      rcases h with ⟨rfl,rfl⟩
      simpa only [sub_zero,zero_sub,neg_sq] using quartic_origin y hy.2
  · exact quartic_uniform i x y

theorem quartic_not_uniform :
    let z : ℝ := 5/4
    quarticPair 0 z <
      quarticPair 0 1 + quarticFeedback 0 1 * (z-1) + quarticLocal 0 0 / 2 * (1-z)^2 := by
  norm_num [quarticPair,quarticFeedback,quarticLocal]

theorem quartic_initial_cost :
    IsLeast ((fun z => z^2/8) '' Set.Icc (-1:ℝ) (5/4)) 0 := by
  refine ⟨⟨0,by norm_num [Set.mem_Icc],by norm_num⟩,?_⟩
  rintro _ ⟨z,_,rfl⟩
  positivity

end BanditRL.OnlineLearning.Leader
