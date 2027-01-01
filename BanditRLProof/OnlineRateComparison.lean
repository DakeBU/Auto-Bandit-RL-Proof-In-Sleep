import BanditRLProof.OnlineBracketObjective

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Evaluate the objective at the prescribed level and compare the two scalar expressions.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

def unconstrainedRate (T : ℕ) (U L ε : ℝ) : ℝ :=
  U*L*Real.sqrt T * (Real.sqrt (2*(lambertW (Real.sqrt T*U*L/(5*ε)).toNNReal : ℝ))-1) - 2*U*L + ε

theorem bracket_optimum (T : ℕ) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε)
    (ha : 1 ≤ biasLevel T U L ε) (hu : biasLevel T U L ε ≤ Real.sqrt T/2) :
    lowerBracket T U L ε (biasLevel T U L ε) =
      U*L*Real.sqrt T * Real.sqrt (2*biasLevel T U L ε-1) *
        (1 - 1/(2*biasLevel T U L ε)) - 2*U*L + ε := by
  let a := Real.sqrt T*U*L/(4*ε)
  have hp : 0 ≤ a := div_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hU.le) hL.le)
    (by positivity)
  have ha' : 1 ≤ a := by
    apply (penalty_threshold a hp).mp
    rw [bias_as_penalty] at ha
    exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1) ha
  have hscale : 4*ε*a = U*L*Real.sqrt T := by
    unfold a
    field_simp
  rw [bracket_objective T _ ha hu,bias_as_penalty,penalty_max_value _ ha']
  rw [← mul_assoc (4*ε),← mul_assoc (4*ε),hscale]

theorem unconstrained_rate_le (T : ℕ) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε)
    (ha : 1 ≤ biasLevel T U L ε) (hu : biasLevel T U L ε ≤ Real.sqrt T/2) :
    unconstrainedRate T U L ε ≤ lowerBracket T U L ε (biasLevel T U L ε) := by
  rw [bracket_optimum T U L ε hU hL he ha hu]
  unfold unconstrainedRate
  have hr := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (rate_lambert_le T U L ε hU hL he)
    (by norm_num : (0:ℝ) ≤ 2))
  have hw := (sub_le_sub_right hr 1).trans (root_net _ ha)
  linarith only [mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ U*L*Real.sqrt T)]

end BanditRL.OnlineLower
