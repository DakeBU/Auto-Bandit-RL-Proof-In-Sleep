import BanditRLProof.OnlineMarginSmooth

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.3 and Example 4.31 with the observation before Example 4.28, pp. 43–45.
Turn two possible labels into signed features. One fixed separator removes the comparator term from the adaptive regret theorem.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace BanditRL.OnlineSmallLoss

def squareLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : ℕ → E) (y : ℕ → ℝ) (t : ℕ) (x : E) : EReal :=
  (squareMargin (y t • z t) x : EReal)

theorem labeled_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z x : E) (y : ℝ) :
    squareMargin (y • z) x = max (1 - y * inner ℝ z x) 0 ^ 2 := by
  simp [squareMargin, sourceHinge, real_inner_smul_left]

theorem signed_feature_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : E) (y R : ℝ)
    (hy : y = -1 ∨ y = 1) (hz : ‖z‖ ≤ R) :
    ‖y • z‖ ≤ R := by
  rcases hy with rfl | rfl <;> simpa using hz

theorem example_4_31 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (D : ℝ) (hD : 0 ≤ D)
    (hd : ∀ x ∈ V.carrier, ∀ y ∈ V.carrier, ‖x - y‖ ≤ D)
    (z : ℕ → E) (y : ℕ → ℝ) (R : ℝ) (T : ℕ)
    (hz : ∀ t < T, ‖z t‖ ≤ R) (hy : ∀ t < T, y t = -1 ∨ y t = 1)
    (x₁ : E) (hx : x₁ ∈ V.carrier) (p : SupportPolicy (E := E))
    (hg : LegalFeedback V (Real.sqrt 2 / 2) D (squareLoss z y) x₁ p T)
    (u : E) (hu : u ∈ V.carrier) (hm : ∀ t < T, 1 ≤ y t * inner ℝ (z t) u) :
    regret V (Real.sqrt 2 / 2) D (squareLoss z y) x₁ p u T ≤ 8 * R^2 * D^2 := by
  have hz' (t : ℕ) (ht : t < T) := signed_feature_bound (z t) (y t) R (hy t ht) (hz t ht)
  have h0 (t : ℕ) (ht : t < T) : squareLoss z y t u = 0 := by
    simp [squareLoss, labeled_square, max_eq_right (sub_nonpos.mpr (hm t ht))]
  have h := adaptive_zero_loss V D hD (2 * R^2) (by positivity) (squareLoss z y) x₁ p hx T
    (fun t _ => (convexExtended_coe_iff _).mpr (square_margin_convex (y t • z t)))
    (fun _ _ _ => EReal.coe_nonneg.mpr (sq_nonneg _))
    (fun t ht => square_margin_self _ R (hz' t ht) V.carrier) hg hd u hu h0
  have he : (∑ t ∈ range T, (squareLoss z y t u).toReal) = 0 := by
    refine Finset.sum_eq_zero fun t ht => ?_
    rw [h0 t (Finset.mem_range.mp ht), EReal.toReal_zero]
  rw [regret, Finset.sum_sub_distrib, he, sub_zero]
  exact h.trans_eq (by ring)

end BanditRL.OnlineSmallLoss
