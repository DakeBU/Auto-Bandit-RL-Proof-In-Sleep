import BanditRLProof.OnlineRoundedPrice
import BanditRLProof.OnlineDiscreteOLO
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Combine the gain lost by flooring with the upper estimate on the discrete price.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

def lowerBracket (T : ℕ) (U L ε A : ℝ) : ℝ :=
  4*ε * ((Real.sqrt T*U*L/(4*ε)) * (2*targetBias T A/Real.sqrt T) -
        (2*targetBias T A/Real.sqrt T) * Real.exp (2*targetBias T A^2/T)) - 2*U*L + ε

theorem rounded_gain (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) (U L : ℝ) (hU : 0 ≤ U) (hL : 0 ≤ L) :
    2*U*targetBias T A*L - 2*U*L ≤ 2*U*roundedBias T A*L := by
  have h := (rounded_legal T A ha hu).2.2
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg hU hL)]

theorem bracket_cancel (T : ℕ) (ht : 0 < T) (U L ε A : ℝ) (he : 0 < ε) :
    lowerBracket T U L ε A =
      2*U*targetBias T A*L - 2*U*L -
      4*ε * (2*targetBias T A/Real.sqrt T) * Real.exp (2*targetBias T A^2/T) + ε := by
  have hp : 0 < Real.sqrt T := by positivity
  unfold lowerBracket
  field_simp
  ring

theorem bracket_price (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2)
    (U L ε : ℝ) (hU : 0 ≤ U) (hL : 0 < L) (he : 0 < ε) :
    lowerBracket T U L ε A ≤
      2*U*roundedBias T A*L - 3*ε/2 * (2*(roundedBias T A:ℝ)/Real.sqrt T+1) * Real.exp (2*(roundedBias T A:ℝ)^2/T + 31/10*(roundedBias T A:ℝ)^4/(T:ℝ)^3) + ε := by
  have hT : 0 < T := by have := horizon_minimum T A ha hu; omega
  rw [bracket_cancel T hT U L ε A he]
  linarith only [rounded_gain T A ha hu U L hU hL.le, rounded_price T A ha hu ε he.le]

end BanditRL.OnlineLower
