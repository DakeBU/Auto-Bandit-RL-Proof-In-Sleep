import BanditRLProof.OnlineLambert

/-!
Orabona, arXiv 1912.13213v10, Theorem A.5, p. 291, attributed to Hoorfar and Hassani (2008), Theorem 2.3.
Apply the exponential tangent inequality with the free shift inside the logarithm.
-/

open Filter
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem lambert_family :
  ∀ (x : ℝ≥0) (C : ℝ), 1/Real.exp 1 < C →
    (lambertW x : ℝ) ≤ Real.log (((x:ℝ) + C) / (1 + Real.log C)) := by
  intro x C hc
  have hc' : 0 < C := lt_trans (by positivity) hc
  have hd : 0 < 1 + Real.log C := by
    have h := Real.log_lt_log (by positivity) hc
    rw [one_div, Real.log_inv, Real.log_exp] at h
    linarith
  let w : ℝ := lambertW x
  have he : w * Real.exp w = x := (lambertW_spec x).1
  apply (Real.le_log_iff_exp_le (by positivity : 0 < ((x:ℝ) + C) / (1 + Real.log C))).mpr
  rw [le_div_iff₀ hd]
  have ht := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (Real.log C - w))
    (Real.exp_pos w).le
  rw [← Real.exp_add,sub_add_cancel,Real.exp_log hc'] at ht
  change Real.exp w * _ ≤ _
  linarith

end BanditRL.OnlineConvex
