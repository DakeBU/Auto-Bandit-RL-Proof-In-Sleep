import BanditRLProof.OnlineLogisticSupport
import BanditRLProof.RL.GradientSmooth
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.22 and Problem 4.4, pp. 42, 49.
Bound the derivative of the sigmoid by a quarter and identify the unique point where the derivative reaches the bound.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineTraining

theorem sigmoid_quarter (x : ℝ) :
    ‖deriv Real.sigmoid x‖ ≤ 1/4 := by
  rw [Real.deriv_sigmoid, Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (Real.sigmoid_nonneg x) (sub_nonneg.mpr (Real.sigmoid_le_one x)))]
  nlinarith [sq_nonneg (Real.sigmoid x - 1/2)]

theorem sigmoid_slope_peak (x : ℝ) :
    deriv Real.sigmoid x = 1/4 ↔ x = 0 := by
  rw [Real.deriv_sigmoid]
  constructor
  · intro h
    apply Real.sigmoid_injective
    rw [Real.sigmoid_zero]
    have he : (Real.sigmoid x - 2⁻¹)^2 = 0 := by nlinarith
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp he)
  · rintro rfl
    norm_num

theorem sigmoid_change (x y : ℝ) :
    |Real.sigmoid x - Real.sigmoid y| ≤ (1/4) * |x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun z _ => (Real.hasDerivAt_sigmoid z).differentiableAt)
      (fun z _ => sigmoid_quarter z) (mem_univ y) (mem_univ x)

end BanditRL.OnlineTraining
