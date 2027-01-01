import BanditRLProof.OnlineDualSize
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 93.
Maximize a scalar quadratic under a cap.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem charge_peak_le (b a c : ℝ) (ha : 0 < a)
    (r : ℝ) (hr : r ≤ c / a) :
    b * r - a / 2 * r ^ 2 ≤
      b * (min b c / a) - a / 2 * (min b c / a) ^ 2 := by
  rcases le_total b c with h | h
  · rw [min_eq_left h]
    field_simp
    nlinarith only [sq_nonneg (a * r - b)]
  · rw [min_eq_right h]
    have hrc := (le_div_iff₀ ha).mp hr
    have hpos := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hrc)
    field_simp
    nlinarith only [hpos, sq_nonneg (a * r - c)]

theorem charge_peak_eq (b a c : ℝ) (ha : 0 < a) :
    b * (min b c / a) - a / 2 * (min b c / a) ^ 2 =
      (b ^ 2 - max (b - c) 0 ^ 2) / (2 * a) := by
  rcases le_total b c with h | h
  · rw [min_eq_left h, max_eq_right (sub_nonpos.mpr h)]
    field_simp
    ring
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
    field_simp
    ring

theorem charge_peak_bound (b a c : ℝ) (ha : 0 < a) :
    (b ^ 2 - max (b - c) 0 ^ 2) / (2 * a) ≤ b / (2 * a) * min b (2 * c) := by
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rcases le_total b (2 * c) with h | h
  · rw [min_eq_left h]
    nlinarith only [sq_nonneg (max (b - c) 0)]
  · rw [min_eq_right h]
    rcases le_total c b with hcb | hcb
    · rw [max_eq_left (sub_nonneg.mpr hcb)]
      nlinarith only [sq_nonneg c]
    · have hb : b ≤ 0 := by linarith only [h, hcb]
      have he := mul_le_mul_of_nonpos_left h hb
      rw [max_eq_right (sub_nonpos.mpr hcb)]
      nlinarith only [he]

end BanditRL.OnlineConvex
