import BanditRLProof.OnlineTargetWitness
import BanditRLProof.OnlinePenaltyMaximum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Distinguish the Lambert W arguments and bound the two square root losses.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

def biasLevel (T : ℕ) (U L ε : ℝ) : ℝ :=
  (lambertW (Real.sqrt (Real.exp 1*T)*U*L/(8*ε)).toNNReal : ℝ)

theorem root_constant : (8:ℝ)/5 ≤ Real.sqrt (Real.exp 1) := by
  have he := Real.exp_one_gt_d9
  have hn := Real.sqrt_nonneg (Real.exp 1)
  have hs := Real.sq_sqrt (Real.exp_pos 1).le
  nlinarith

theorem bias_as_penalty (T : ℕ) (U L ε : ℝ) :
    biasLevel T U L ε = penaltyLevel (Real.sqrt T*U*L/(4*ε)) := by
  unfold biasLevel penaltyLevel
  rw [Real.sqrt_mul (Real.exp_pos 1).le]
  have hv : Real.sqrt (Real.exp 1)*Real.sqrt T*U*L/(8*ε) =
      Real.sqrt T*U*L/(4*ε) * Real.sqrt (Real.exp 1)/2 := by
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [hv]

theorem rate_lambert_le (T : ℕ) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε) :
    (lambertW (Real.sqrt T*U*L/(5*ε)).toNNReal : ℝ) ≤ biasLevel T U L ε := by
  unfold biasLevel
  apply nonnegative_lambert_order
  apply Real.toNNReal_mono
  rw [Real.sqrt_mul (Real.exp_pos 1).le]
  have hp : 0 ≤ Real.sqrt T*U*L := mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hU.le) hL.le
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_right root_constant (mul_nonneg hp he.le)]

theorem shifted_root (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt (2*x) ≤ Real.sqrt (2*x-1) + 1/2 := by
  have hq : 1 ≤ Real.sqrt (2*x-1) := by
    rw [Real.le_sqrt (by norm_num) (by linarith)]
    linarith
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity,by nlinarith [Real.sq_sqrt (show 0 ≤ 2*x-1 by linarith)]⟩

theorem root_discount (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt (2*x-1)/(2*x) ≤ 1/2 := by
  apply (div_le_iff₀ (by linarith : 0 < 2*x)).mpr
  apply Real.sqrt_le_iff.mpr
  exact ⟨by linarith,by nlinarith [sq_nonneg (x-1)]⟩

theorem root_net (x : ℝ) (hx : 1 ≤ x) :
    Real.sqrt (2*x)-1 ≤ Real.sqrt (2*x-1) * (1 - 1/(2*x)) := by
  rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
  linarith [shifted_root x hx,root_discount x hx]

end BanditRL.OnlineLower
