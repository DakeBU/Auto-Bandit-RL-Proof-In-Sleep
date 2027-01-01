import BanditRLProof.OnlineSigmoidChange

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.22 and Problem 4.4, pp. 42, 49.
Calculate the gradient of the logarithmic loss and account for both feature-norm factors in its Lipschitz bound.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineTraining

theorem log_sum_exp_slope (x : ℝ) :
    HasDerivAt (fun r : ℝ => Real.log (1 + Real.exp r)) (Real.sigmoid x) x := by
  have hh := ((Real.hasDerivAt_exp x).const_add 1).log (by positivity)
  convert hh using 1
  rw [Real.sigmoid_def, Real.exp_neg]
  have := Real.exp_pos x
  field_simp
  exact add_comm _ _

theorem log_margin_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (x : E) :
    HasGradientAt (fun w : E => Real.log (1 + Real.exp (inner ℝ v w)))
      (Real.sigmoid (inner ℝ v x) • v) x := by
  have hh := (log_sum_exp_slope (inner ℝ v x)).comp_hasFDerivAt x
    (innerSL ℝ v).hasFDerivAt
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hh using 1
  ext u
  simp

theorem log_margin_change {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (x y : E) :
    ‖gradient (fun w : E => Real.log (1 + Real.exp (inner ℝ v w))) x -
      gradient (fun w : E => Real.log (1 + Real.exp (inner ℝ v w))) y‖ ≤
        (‖v‖^2 / 4) * ‖x-y‖ := by
  rw [(log_margin_gradient v x).gradient, (log_margin_gradient v y).gradient,
    ← sub_smul, norm_smul, Real.norm_eq_abs]
  have he := sigmoid_change (inner ℝ v x) (inner ℝ v y)
  rw [← inner_sub_right] at he
  calc
    _ ≤ 1/4 * (‖v‖ * ‖x-y‖) * ‖v‖ := by
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact he.trans (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num))
    _ = _ := by ring

theorem log_margin_upper {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (s : ℝ) (hs : (‖v‖^2 / 4) ≤ s) :
    smoothRelative (fun w : E => ‖w‖)
      (fun w : E => Real.log (1 + Real.exp (inner ℝ v w))) univ s := by
  apply (BanditRLProof.PolicyGradient.smooth_equiv (le_trans (by positivity) hs)).mp
  refine ⟨fun x => (log_margin_gradient v x).differentiableAt, ?_⟩
  intro x y
  exact (log_margin_change v x y).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))

end BanditRL.OnlineTraining
