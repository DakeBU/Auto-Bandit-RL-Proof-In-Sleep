import BanditRLProof.OnlineBregmanProjection

/-!
Orabona, arXiv 1912.13213v10, Definitions 6.3 and 6.4, pp. 63–64. Strict convexity gives a strict tangent bound
at every differentiable base, and the divergence vanishes only at the base.
-/

open BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

theorem chord_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E} (hX : Convex ℝ X)
    (ψ : E → ℝ) :
    StrictConvexOn ℝ X ψ ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) < a * ψ x + (1-a) * ψ y := by
  constructor
  · intro hs x hx y hy hxy a ha ha'
    exact hs.2 hx hy hxy ha (sub_pos.mpr ha') (by ring)
  · intro h
    refine ⟨hX,?_⟩
    intro x hx y hy hne a b ha hb hab
    have eb : b = 1-a := by linarith
    rw [eb]
    exact h x hx y hy hne a ha (by linarith)

theorem strict_tangent :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Set E) (ψ : E → ℝ), Convex ℝ X →
    (StrictConvexOn ℝ X ψ ↔ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) < a * ψ x + (1-a) * ψ y) ∧
    (StrictConvexOn ℝ X ψ → ∀ x ∈ X, ∀ y ∈ X, DifferentiableAt ℝ ψ y →
      divergence ψ x y = ψ x - ψ y - inner ℝ (gradient ψ y) (x-y) ∧
      0 ≤ divergence ψ x y ∧ (divergence ψ x y = 0 ↔ x = y) ∧
      (x ≠ y → ψ y + inner ℝ (gradient ψ y) (x-y) < ψ x)) := by
  intro E inst ip fd X ψ hc
  refine ⟨chord_iff hc ψ,?_⟩
  intro hs x hx y hy hd
  have hmin : IsMinOn (fun z => divergence ψ z y) X y := by
    intro z hz
    exact (divergence_self ψ y).le.trans (divergence_nonneg X ψ hs.convexOn z y hz hy hd)
  have he := divergence_eq_gradient ψ x y hd
  have hn := divergence_nonneg X ψ hs.convexOn x y hx hy hd
  have eq : divergence ψ x y = 0 ↔ x = y := by
    constructor
    · intro h
      have hm : IsMinOn (fun z => divergence ψ z y) X x :=
        fun z hz => h.le.trans (divergence_nonneg X ψ hs.convexOn z y hz hy hd)
      exact (strict_divergence hs y).eq_of_isMinOn hm hmin hx hy
    · rintro rfl
      exact divergence_self _ _
  refine ⟨he,hn,eq,?_⟩
  intro hxy
  have hpos : 0 < divergence ψ x y := hn.lt_of_ne (Ne.symm (mt eq.mp hxy))
  linarith only [he,hpos]

end BanditRL.OnlineConvex
