import BanditRLProof.OnlineLeaderBalance
import BanditRLProof.OnlineSubgradientBasic

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Remark 7.28.
Compute the exact remainders of two real losses and verify global supports.
-/

open Set Finset BanditRL.OnlineConvex
open scoped InnerProductSpace

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def quarticPair (i : ℕ) (z : ℝ) : ℝ :=
  if i = 0 then ((z-1)^4+z^2)/8 - z/2 else z + (z-1)^2/8

def quarticFeedback (i : ℕ) (z : ℝ) : ℝ :=
  if i = 0 then (z-1)^3/2 + z/4 - 1/2 else 1 + (z-1)/4

theorem first_loss_remainder (x y : ℝ) :
    quarticPair 0 y - (quarticPair 0 x + quarticFeedback 0 x * (y-x)) =
      (y-x)^2 / 8 * ((y+x-2)^2 + 2*(x-1)^2 + 1) := by
  norm_num [quarticPair,quarticFeedback]
  ring

theorem second_loss_remainder (i : ℕ) (hi : i ≠ 0) (x y : ℝ) :
    quarticPair i y - (quarticPair i x + quarticFeedback i x * (y-x)) = (y-x)^2 / 8 := by
  simp only [quarticPair,quarticFeedback,if_neg hi]
  ring

theorem quartic_uniform (i : ℕ) (x y : ℝ) :
    quarticPair i x + quarticFeedback i x * (y-x) + (1/4)/2 * (x-y)^2 ≤ quarticPair i y := by
  by_cases hi : i = 0
  · subst i
    nlinarith only [first_loss_remainder x y,
      mul_nonneg (sq_nonneg (y-x)) (sq_nonneg (y+x-2)),
      mul_nonneg (sq_nonneg (y-x)) (sq_nonneg (x-1))]
  · linarith only [second_loss_remainder i hi x y]

theorem quartic_supports (i : ℕ) :
    SourceProper (fun z => (quarticPair i z : EReal)) ∧
    ∀ x : ℝ, quarticFeedback i x ∈ SourceSubdifferential (fun z => (quarticPair i z : EReal)) x := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _,0,quarticPair i 0,rfl⟩,?_⟩
  intro x y
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,show inner ℝ (quarticFeedback i x) (y-x) = quarticFeedback i x * (y-x) from RCLike.inner_apply' _ _]
  nlinarith only [quartic_uniform i x y,sq_nonneg (x-y)]

end BanditRL.OnlineLearning.Leader
