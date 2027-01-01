import BanditRLProof.OnlineSubgradientAbsolute
import BanditRLProof.OnlinePenaltyImage
import BanditRLProof.OnlineSelfEnergy
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.28, pp. 43–44.
Translate a supporting inequality for the absolute value, then add the derivative of half the square. Keep the whole subdifferential.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace BanditRL.OnlineSmallLoss

def shiftedKink (x : ℝ) : ℝ := 1 / 2 * x^2 + |x - 2|

theorem abs_shift_support (c x : ℝ) :
    SourceSubdifferential (fun y : ℝ => ((|y - c| : ℝ) : EReal)) x =
      SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (x - c) := by
  ext g
  constructor
  · intro h y
    have hy := h (y+c)
    simpa only [add_sub_cancel_right, show y+c-x = y-(x-c) by ring] using hy
  · intro h y
    simpa only [show y-c-(x-c) = y-x by ring] using h (y-c)

theorem shifted_support (x : ℝ) :
    SourceSubdifferential (fun z => (shiftedKink z : EReal)) x =
      if x < 2 then {x - 1} else if x = 2 then Icc (1 : ℝ) 3 else {x + 1} := by
  have hc : ConvexOn ℝ univ (fun z : ℝ => |z-2|) := by
    refine ⟨convex_univ, ?_⟩
    intro a _ b _ u v hu hv huv
    simp only [smul_eq_mul]
    rw [show u*a+v*b-2 = u*(a-2)+v*(b-2) by nlinarith]
    simpa only [abs_mul,abs_of_nonneg hu,abs_of_nonneg hv] using
      abs_add_le (u*(a-2)) (v*(b-2))
  have he := BanditRL.OnlineTraining.penalty_image 1 (by norm_num) _ hc x
  simp only [Real.norm_eq_abs, sq_abs, one_smul] at he
  unfold shiftedKink
  rw [he, abs_shift_support, example_2_24]
  rcases lt_trichotomy x 2 with h|h|h
  · rw [if_neg (show ¬ 0 < x - 2 by linarith), if_neg (show x - 2 ≠ 0 by linarith),
      if_pos h, image_singleton]
    simp only [sub_eq_add_neg]
  · subst x
    norm_num
  · simp [not_lt.mpr h.le,h.ne',sub_pos.mpr h]

end BanditRL.OnlineSmallLoss
