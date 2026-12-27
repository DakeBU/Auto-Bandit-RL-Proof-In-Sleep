import BanditRLProof.OnlineLogMargin

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.22 and Problem 4.4, pp. 42, 49.
Restrict the gradient estimate to a line and recover the least globally admissible smoothness parameter from a derivative at zero.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineTraining

theorem log_margin_axis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (s : ℝ)
    (hs : smoothRelative (fun w : E => ‖w‖)
      (fun w : E => Real.log (1 + Real.exp (inner ℝ v w))) univ s)
    (t u : ℝ) :
    |Real.sigmoid (t * ‖v‖^2) - Real.sigmoid (u * ‖v‖^2)| ≤ s * |t-u| := by
  by_cases hv : v = 0
  · simpa [hv] using (mul_nonneg hs.1 (abs_nonneg (t-u)))
  have he := ((BanditRLProof.PolicyGradient.smooth_equiv hs.1).mpr hs).2 (t • v) (u • v)
  rw [(log_margin_gradient v _).gradient, (log_margin_gradient v _).gradient,
    real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    ← sub_smul, ← sub_smul, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, ← mul_assoc] at he
  exact le_of_mul_le_mul_right he (norm_pos_iff.mpr hv)

theorem log_margin_modulus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) (s : ℝ) :
    smoothRelative (fun w : E => ‖w‖)
      (fun w : E => Real.log (1 + Real.exp (inner ℝ v w))) univ s ↔
      (‖v‖^2 / 4) ≤ s := by
  refine ⟨fun hs => ?_, log_margin_upper v s⟩
  have hd : HasDerivAt (fun t : ℝ => Real.sigmoid (t * ‖v‖^2)) (‖v‖^2 / 4) 0 := by
    have hh := (Real.hasDerivAt_sigmoid ((0 : ℝ) * ‖v‖^2)).comp 0
      ((hasDerivAt_id' (0 : ℝ)).mul_const (‖v‖^2))
    convert hh using 1
    rw [zero_mul, Real.sigmoid_zero]
    ring
  have hu := hd.le_of_lip' hs.1 (Filter.Eventually.of_forall fun t => by
    simpa only [Real.norm_eq_abs] using log_margin_axis v s hs t 0)
  rwa [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hu

end BanditRL.OnlineTraining
