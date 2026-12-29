import BanditRLProof.OnlineSquareMargin

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 and Example 4.31 with the observation before Example 4.28, pp. 43–45.
Use nonexpansiveness and Cauchy–Schwarz to obtain a uniform gradient modulus. Transfer that modulus to the self-bound on any region.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

theorem square_margin_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (R : ℝ)
    (hv : ‖v‖ ≤ R) :
    smoothRelative (fun x : E => ‖x‖) (squareMargin v) univ (2 * R^2) := by
  apply (BanditRLProof.PolicyGradient.smooth_equiv (by positivity)).mp
  refine ⟨fun x => (square_margin_gradient v x).differentiableAt, ?_⟩
  intro x y
  let X := 1 - inner ℝ v x
  let Y := 1 - inner ℝ v y
  have hl : |max X 0 - max Y 0| ≤ |X - Y| := by
    simpa [Real.dist_eq] using (LipschitzWith.id.max_const 0).dist_le_mul X Y
  have hi : |X - Y| ≤ ‖v‖ * ‖x - y‖ := by
    rw [show X - Y = -inner ℝ v (x-y) by rw [inner_sub_right]; unfold X Y; ring, abs_neg]
    exact abs_real_inner_le_norm _ _
  rw [(square_margin_gradient v x).gradient, (square_margin_gradient v y).gradient,
    ← sub_smul, ← mul_sub, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ 2 * (R * ‖x - y‖) * R := by
      have hr := hl.trans (hi.trans (mul_le_mul_of_nonneg_right hv (norm_nonneg _)))
      have hR := (norm_nonneg _).trans hv
      gcongr
    _ = _ := by ring

theorem square_margin_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (v : E) (R : ℝ)
    (hv : ‖v‖ ≤ R) (V : Set E) :
    SelfBoundedOn (fun x : E => ‖x‖) (fun x => (squareMargin v x : EReal)) V (2 * R^2) := by
  have hn : normLaw (fun x : E => ‖x‖) :=
    ⟨norm_nonneg, fun _ => norm_eq_zero, fun a x => norm_smul a x, norm_add_le⟩
  have hb : BddBelow (Set.range (squareMargin v)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x, rfl⟩
    exact sq_nonneg _
  have hs := smooth_self _ _ _ hn (square_margin_convex v) hb (square_margin_smooth v R hv)
  exact self_mono _ _ _ _ hs V (subset_univ _) _ le_rfl

end BanditRL.OnlineSmallLoss
