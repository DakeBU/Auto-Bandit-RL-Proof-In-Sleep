import BanditRLProof.OnlineSquareQuotient
import BanditRLProof.OnlineLambertBounds

/-!
Orabona, arXiv 1912.13213v10, Theorem A.7, p. 293. Both logarithmic bounds including the endpoint.
Use the original coefficient of Theorem A.6 inside the square root.
-/

open scoped NNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem square_penalty (b c w : ℝ) (hb : 0 < b) (hc : 0 ≤ c) (hw : 0 ≤ w)
    (h : w ≤ Real.log (c^2/b^2+1)) :
    b ≤ b * Real.exp (w/2) ∧ b * Real.exp (w/2) ≤ Real.sqrt (c^2+b^2) ∧
      Real.sqrt (c^2+b^2) ≤ c+b := by
  have he := (Real.le_log_iff_exp_le (by positivity : 0 < c^2/b^2+1)).mp h
  refine ⟨le_mul_of_one_le_right hb.le (Real.one_le_exp (by positivity)),?_,?_⟩
  · apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq (Real.exp _),← Real.exp_add,add_halves]
    calc
      _ ≤ b^2*(c^2/b^2+1) := mul_le_mul_of_nonneg_left he (sq_nonneg _)
      _ = _ := by field_simp
  · exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith [mul_nonneg hc hb.le]⟩

theorem square_window :
  ∀ (a b θ : ℝ), 0 < a → 0 < b →
    let L := Real.log (a*θ^2/b^2 + 1)
    let c := Real.sqrt a * |θ|
    let v := fenchelConjugate (fun x : ℝ => ((b*Real.exp (x^2/(2*a)) : ℝ) : EReal)) θ
    ((c * (Real.sqrt (6321/10000 * L) - 1) - b : ℝ) : EReal) ≤ v ∧
    v ≤ ((c * Real.sqrt L - b : ℝ) : EReal) := by
  intro a b θ ha hb L c v
  let t := a*θ^2/b^2
  let w : ℝ := lambertW t.toNNReal
  have hw : 0 ≤ w := (lambertW t.toNNReal).property
  have ht : 0 ≤ t := by unfold t; positivity
  have hc : 0 ≤ c := by unfold c; positivity
  have hs := lambert_sandwich t.toNNReal
  rw [Real.coe_toNNReal _ ht] at hs
  change 6321 / 10000 * L ≤ w ∧ w ≤ L at hs
  have ht' : c^2/b^2 = t := by
    unfold c t
    rw [mul_pow,Real.sq_sqrt ha.le,sq_abs]
  obtain ⟨hl,hm,hu⟩ := square_penalty b c w hb hc hw (by rw [ht'];exact hs.2)
  have he : v = ((c * Real.sqrt w - b * Real.exp (w/2) : ℝ) : EReal) :=
    (square_quotient a b θ ha hb).1
  rw [he,EReal.coe_le_coe_iff,EReal.coe_le_coe_iff]
  constructor
  · linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.1) hc]
  · exact sub_le_sub (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hs.2) hc) hl

end BanditRL.OnlineConvex
