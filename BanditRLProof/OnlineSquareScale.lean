import BanditRLProof.OnlineLambert
import Mathlib.Data.Sign.Basic

/-!
Orabona, arXiv 1912.13213v10, Theorem A.7, p. 293. The scaling map is bijective. A supporting inequality
for the exponential gives strict loss at every other point.
-/

open scoped NNReal
open SignType

noncomputable section

namespace BanditRL.OnlineConvex

theorem square_rescale :
  ∀ (a b θ : ℝ), 0 < a → 0 < b →
    let u := Real.sqrt a * θ / b
    Function.Bijective (fun y : ℝ => Real.sqrt a * y) ∧
    ∀ y : ℝ, θ * (Real.sqrt a * y) - b * Real.exp ((Real.sqrt a * y)^2/(2*a)) =
      b * (u * y - Real.exp (y^2/2)) := by
  intro a b θ ha hb u
  have hs := Real.sqrt_pos.2 ha
  refine ⟨⟨fun x y h => mul_left_cancel₀ hs.ne' h,fun x => ⟨x / Real.sqrt a, ?_⟩⟩,?_⟩
  · exact mul_div_cancel₀ x hs.ne'
  · intro y
    rw [show (Real.sqrt a * y)^2/(2*a) = y^2/2 by
      rw [mul_pow,Real.sq_sqrt ha.le]
      field_simp]
    unfold u
    field_simp

theorem square_strict (q y u : ℝ) (h : Real.exp (q^2/2) * q = u) (hne : y ≠ q) :
    u*y - Real.exp (y^2/2) < u*q - Real.exp (q^2/2) := by
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y^2/2-q^2/2))
    (Real.exp_pos (q^2/2)).le
  rw [← Real.exp_add,add_sub_cancel] at ht
  have hp := mul_pos (Real.exp_pos (q^2/2)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  rw [← h]
  linarith

end BanditRL.OnlineConvex
