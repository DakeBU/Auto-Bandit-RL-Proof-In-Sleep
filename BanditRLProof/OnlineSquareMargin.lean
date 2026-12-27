import BanditRLProof.OnlineSmoothSelf

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 and Example 4.31 with the observation before Example 4.28, pp. 43–45.
Square the existing positive margin deficit. Compute the derivative at the join as well as off it. Prove global convexity.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

def squareMargin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v x : E) : ℝ :=
  (sourceHinge v x).toReal ^ 2

theorem positive_square_derivative (t : ℝ) :
    HasDerivAt (fun u : ℝ => max u 0 ^ 2) (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with h | rfl | h
  · rw [max_eq_right h.le, mul_zero]
    apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds h] with x hx
    simp [max_eq_right hx.le]
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have he : (fun u : ℝ => u⁻¹ • (max (0 + u) 0 ^ 2 - max (0 : ℝ) 0 ^ 2)) =
        (fun u : ℝ => max u 0) := by
      funext u
      rcases le_or_gt u 0 with hu | hu
      · simp [max_eq_right hu]
      · simp [max_eq_left hu.le, smul_eq_mul]
        field_simp
    rw [he]
    simpa using ((continuous_id.max (continuous_const (y := (0 : ℝ)))).continuousWithinAt
      (x := 0) (s := ({0} : Set ℝ)ᶜ)).tendsto
  · rw [max_eq_left h.le]
    have hd : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_id' t).pow 2
    apply hd.congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds h] with x hx
    rw [max_eq_left hx.le]

theorem square_margin_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v x : E) :
    HasGradientAt (squareMargin v) ((-2 * max (1 - inner ℝ v x) 0) • v) x := by
  have ha := ((innerSL ℝ v).hasFDerivAt (x := x)).const_sub 1
  have hh := (positive_square_derivative (1 - inner ℝ v x)).comp_hasFDerivAt x ha
  apply hasGradientAt_iff_hasFDerivAt.mpr
  convert hh using 1
  ext u
  simp

theorem square_margin_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    ConvexOn ℝ univ (squareMargin v) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let X := max (1 - inner ℝ v x) 0
  let Y := max (1 - inner ℝ v y) 0
  have hm : max (1 - inner ℝ v (a • x + b • y)) 0 ≤ a * X + b * Y := by
    refine max_le ?_ (add_nonneg (mul_nonneg ha (le_max_right _ _))
      (mul_nonneg hb (le_max_right _ _)))
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    calc
      _ = a * (1 - inner ℝ v x) + b * (1 - inner ℝ v y) := by linarith
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
  simp only [squareMargin, sourceHinge, EReal.toReal_coe, smul_eq_mul]
  refine (pow_le_pow_left₀ (le_max_right _ _) hm 2).trans ?_
  change (a * X + b * Y) ^ 2 ≤ a * X ^ 2 + b * Y ^ 2
  have ht := mul_nonneg (mul_nonneg ha hb) (sq_nonneg (X - Y))
  linear_combination ht + (a * X ^ 2 + b * Y ^ 2) * hab

end BanditRL.OnlineSmallLoss
