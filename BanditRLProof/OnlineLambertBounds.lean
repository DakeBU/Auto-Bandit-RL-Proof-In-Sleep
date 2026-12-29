import BanditRLProof.OnlineLambert
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Orabona, arXiv 1912.13213v10, Theorem A.6, p. 292, attributed to Orabona and Pál (2016), Lemma 17.
An independent stronger lower bound, the exact printed sandwich and a correction
to the numerical crossing in the proof. Reuse the existing upper bound.
-/

open Filter
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem exponential_bridge (w : ℝ) (hw : 0 ≤ w) :
    w + Real.exp (-w) ≤ Real.exp (w/2) := by
  have hneg : Real.exp (-w) ≤ 1/(1+w) := by
    rw [Real.exp_neg,one_div]
    exact inv_anti₀ (by positivity) (by simpa [add_comm] using Real.add_one_le_exp w)
  have hr : w + 1/(1+w) ≤ 1 + w/2 + (w/2)^2 / 2 := by
    rw [← le_sub_iff_add_le',div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hw (sq_nonneg (2*w-3)),sq_nonneg w]
  exact (add_le_add_right hneg w).trans
    (hr.trans (Real.quadratic_le_exp_of_nonneg (by positivity)))

theorem lambert_two_thirds :
  ∀ x : ℝ≥0, (2/3:ℝ) * Real.log ((x:ℝ)+1) ≤ (lambertW x : ℝ) := by
  intro x
  let w : ℝ := lambertW x
  have h := mul_le_mul_of_nonneg_left (exponential_bridge w (lambertW x).property)
    (Real.exp_pos w).le
  have he : w * Real.exp w = x := (lambertW_spec x).1
  rw [mul_add,mul_comm (Real.exp w) w,he,← Real.exp_add,add_neg_cancel,Real.exp_zero,
    ← Real.exp_add] at h
  have hh := (Real.log_le_iff_le_exp (by positivity : 0 < (x:ℝ)+1)).mpr h
  change _ ≤ w
  linarith

theorem lambert_sandwich :
  ∀ x : ℝ≥0, (6321/10000:ℝ) * Real.log ((x:ℝ)+1) ≤ (lambertW x : ℝ) ∧
    (lambertW x : ℝ) ≤ Real.log ((x:ℝ)+1) := by
  intro x
  have hl : 0 ≤ Real.log ((x:ℝ)+1) := Real.log_nonneg (by simp)
  constructor
  · linarith [lambert_two_thirds x]
  · simpa only [add_comm] using lambertW_le_log x

theorem exact_crossing :
  let e := Real.exp 1
  let b := e-1
  0 < b ∧ e*b/((e+1)*b+1) = b/(Real.log (1+b)*(b+1)) ∧
    b/(Real.log (1+b)*(b+1)) = 1-1/e ∧ 6321/10000 < 1-1/e := by
  intro e b
  have he : 2.7182818283 < e := Real.exp_one_gt_d9
  have hp : 0 < e := by linarith
  have hb : 0 < b := by unfold b; linarith
  have hl : Real.log (1+b) = 1 := by
    rw [show 1+b = e by unfold b;ring]
    exact Real.log_exp 1
  rw [hl]
  refine ⟨hb,?_,?_,?_⟩
  · field_simp
    unfold b
    ring
  · field_simp
    unfold b
    ring
  · rw [lt_sub_iff_add_lt',← lt_sub_iff_add_lt,div_lt_iff₀ hp]
    linarith

end BanditRL.OnlineConvex
