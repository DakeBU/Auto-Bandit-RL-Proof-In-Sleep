import BanditRLProof.OnlineStrictChord
import BanditRLProof.OnlineMirrorUpdate

/-!
Orabona, arXiv 1912.13213v10, Pages 63–64 and (6.4). Strong convexity implies strict convexity and gives
a quadratic divergence bound in the original norm, including a non-Euclidean norm.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader

noncomputable section

namespace BanditRL.OnlineConvex

theorem chord_strong {E : Type*} [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ} (hp : normLaw p) {ψ : E → ℝ} {V : Set E} {μ : ℝ} (hm : 0 < μ)
    (hv : Convex ℝ V)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2) :
    StrictConvexOn ℝ V ψ := by
  apply (chord_iff hv ψ).mpr
  intro x hx y hy hne a ha ha'
  have h : p (x-y) ≠ 0 := fun eq => hne (sub_eq_zero.mp ((hp.2.1 _).mp eq))
  have h' := sub_pos.mpr ha'
  exact (hs x hx y hy a ha ha').trans_lt (sub_lt_self _ (by positivity))

theorem strong_gap :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (ψ : E → ℝ) (V : Set E) (μ : ℝ),
    0 < μ → Convex ℝ V →
    (∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2) →
    StrictConvexOn ℝ V ψ ∧
    ∀ x ∈ V, ∀ y ∈ V, DifferentiableAt ℝ ψ y →
      μ/2 * p (x-y)^2 ≤ divergence ψ x y := by
  intro E inst ip fd p hp ψ V μ hm hv hs
  have ht := chord_strong hp hm hv hs
  refine ⟨ht,?_⟩
  intro x hx y hy hd
  obtain ⟨_,_,hq⟩ := restriction_geometry hp ⟨y,hy⟩ hv hm hs
  have hg : gradient ψ y ∈ SourceSubdifferential (restrictedPenalty V ψ) y := by
    intro z
    by_cases hz : z ∈ V
    · rw [restricted_eq _ _ hy,restricted_eq _ _ hz,← EReal.coe_add,EReal.coe_le_coe_iff]
      have hn := divergence_nonneg V ψ ht.convexOn z y hz hy hd
      rw [divergence_eq_gradient _ _ _ hd] at hn
      linarith
    · simp [restrictedPenalty,extendedIndicator,hz]
  have h := hq y _ hg x
  rw [restricted_eq _ _ hy,restricted_eq _ _ hx,← EReal.coe_add,EReal.coe_le_coe_iff] at h
  rw [divergence_eq_gradient _ _ _ hd]
  linarith only [h]

end BanditRL.OnlineConvex
