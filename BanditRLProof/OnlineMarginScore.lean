import BanditRLProof.OnlineExpConcavityRules
import BanditRLProof.OnlineLogMargin
import Mathlib.Analysis.Convex.Deriv

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 125–126 and 139, Example 7.37, Proposition 7.38, Remark 7.40 and Problem 7.7.
Differentiate the transformed scalar logistic loss and bound its curvature on a left half-line.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

def marginScore (a t : ℝ) : ℝ :=
  Real.exp (-a * Real.log (1 + Real.exp t))

def marginRate (a t : ℝ) : ℝ :=
  -a * marginScore a t * Real.sigmoid t

theorem margin_score_deriv (a t : ℝ) :
    HasDerivAt (marginScore a) (marginRate a t) t := by
  have h := ((BanditRL.OnlineTraining.log_sum_exp_slope t).const_mul (-a)).exp
  unfold marginRate marginScore
  convert h using 1
  ring

theorem margin_rate_deriv (a t : ℝ) :
    HasDerivAt (marginRate a)
      (a * marginScore a t * Real.sigmoid t * ((1 + a) * Real.sigmoid t - 1)) t := by
  have h := ((margin_score_deriv a t).const_mul (-a)).mul (Real.hasDerivAt_sigmoid t)
  convert h using 1
  unfold marginRate
  ring

theorem margin_sigmoid_bound {a t : ℝ} :
    (1 + a) * Real.sigmoid t ≤ 1 ↔ a ≤ Real.exp (-t) := by
  rw [Real.sigmoid_def,← div_eq_mul_inv,div_le_iff₀ (by positivity : 0 < 1 + Real.exp (-t))]
  simp

theorem margin_score_concave {a U : ℝ} (ha : 0 < a) (hb : a ≤ Real.exp (-U)) :
    ConcaveOn ℝ (Iic U) (marginScore a) := by
  let q (t : ℝ) := a * marginScore a t * Real.sigmoid t * ((1 + a) * Real.sigmoid t - 1)
  refine concaveOn_of_hasDerivWithinAt2_nonpos (f' := marginRate a) (f'' := q)
    (convex_Iic U) (fun t _ => (margin_score_deriv a t).continuousAt.continuousWithinAt)
    (fun t _ => (margin_score_deriv a t).hasDerivWithinAt)
    (fun t _ => (margin_rate_deriv a t).hasDerivWithinAt) ?_
  intro t ht
  have h : t ≤ U := mem_Iic.mp (interior_subset ht)
  have H := hb.trans (Real.exp_le_exp.mpr (neg_le_neg h))
  exact mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (mul_nonneg ha.le (Real.exp_pos _).le) (Real.sigmoid_nonneg _))
    (sub_nonpos.mpr (margin_sigmoid_bound.mpr H))

end BanditRL.OnlineLearning.ExpConcavity
