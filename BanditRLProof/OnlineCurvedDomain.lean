import BanditRLProof.OnlineHarmonicRegret

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 4.7, Corollary 4.8 and Remark 4.9, pp. 19–20, 34–35 and 37–38.
Corollary 4.8 and Remark 4.9. For positive horizon and common positive modulus recover the logarithmic bound. A single such loss implies diameter at most 2L/μ.
-/

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem corollary_4_8 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (μ : ℝ) (hm : 0 < μ)
    (loss : ℕ → E → EReal) (x₁ : E) (p : SupportPolicy (E := E))
    (T : ℕ) (hx : x₁ ∈ V.carrier)
    (hl : ∀ t < T, BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (loss t))
    (hc : ∀ t < T, curvature (loss t) V.carrier μ)
    (hg : LegalFeedback V (curvedStep (fun _ => μ)) loss x₁ p T)
    (L : ℝ≥0) (ho : ∀ t < T, ∃ U, IsOpen U ∧ V.carrier ⊆ U ∧ SourceLipschitzOn (loss t) U L)
    (ht : 0 < T) (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep (fun _ => μ)) loss x₁ p u T ≤
      (L : ℝ)^2 / (2*μ) * (1 + Real.log T) := by
  cases T with
  | zero => exact False.elim ((lt_irrefl 0) ht)
  | succ n =>
    apply bounded_regret V μ hm loss x₁ p (n+1) hx hl hc hg (L : ℝ) _ u hu
    intro t h
    exact support_open V (loss t) L (ho t h) _
      (output_mem V (curvedStep (fun _ => μ)) loss x₁ p hx t) _ (hg t h)

theorem remark_4_9 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) (f : E → EReal)
    (hf : BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V f) (μ : ℝ) (hm : 0 < μ)
    (hc : curvature f V.carrier μ) (L : ℝ≥0)
    (ho : ∃ U, IsOpen U ∧ V.carrier ⊆ U ∧ SourceLipschitzOn f U L) :
    (∀ x ∈ V.carrier, ∀ y ∈ V.carrier, ‖x-y‖ ≤ 2 * (L : ℝ) / μ) ∧
      Bornology.IsBounded V.carrier := by
  have hpair (x : E) (hx : x ∈ V.carrier) (y : E) (hy : y ∈ V.carrier) :
      (f x).toReal - (f y).toReal ≤ (L:ℝ) * ‖x-y‖ - μ/2 * ‖x-y‖^2 := by
    obtain ⟨g,hg⟩ := hf.2 x hx
    exact (curvature_gap V f hf μ hm hc x hx g hg y hy).trans
      (sub_le_sub ((real_inner_le_norm g (x-y)).trans
        (mul_le_mul_of_nonneg_right (support_open V f L ho x hx g hg) (norm_nonneg _))) le_rfl)
  have hdiam (x : E) (hx : x ∈ V.carrier) (y : E) (hy : y ∈ V.carrier) :
      ‖x-y‖ ≤ 2 * (L:ℝ) / μ := by
    have h := hpair y hy x hx
    rw [norm_sub_rev y x] at h
    rw [le_div_iff₀ hm]
    rcases (norm_nonneg (x-y)).eq_or_lt with hz|hp
    · rw [← hz,zero_mul]
      positivity
    · apply le_of_mul_le_mul_right _ hp
      linarith only [h,hpair x hx y hy]
  refine ⟨hdiam,?_⟩
  obtain ⟨x,hx⟩ := V.nonempty
  apply (Metric.isBounded_iff_subset_closedBall x).mpr
  refine ⟨2 * (L:ℝ) / μ,fun y hy => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm]
  exact hdiam y hy x hx

end BanditRL.OnlineSubgradientPolicy
