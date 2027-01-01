import BanditRLProof.OnlineSubgradientInterior
import Mathlib.Analysis.Convex.Topology

/-!
Orabona, arXiv 1912.13213v10, Theorem A.1, p. 291. Every point on the segment is a finite
interior point and supports a selection of subgradients.
-/

open Set

noncomputable section

namespace BanditRL.OnlineConvex

theorem interior_segment :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal), SourceProper f → IsConvexExtended f →
    ∀ x y : E, x ∈ interior (effectiveDomain f) → y ∈ interior (effectiveDomain f) →
    let z := fun t : ℝ => t • y + (1-t) • x
    (∀ t ∈ Icc (0:ℝ) 1, z t ∈ interior (effectiveDomain f) ∧
      ((f (z t)).toReal : EReal) = f (z t)) ∧
    ∃ g : ℝ → E, ∀ t ∈ Icc (0:ℝ) 1, g t ∈ SourceSubdifferential f (z t) := by
  intro E _ _ _ f hf hc x y hx hy z
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : z t ∈ interior (effectiveDomain f) :=
    (convex_effectiveDomain f hc).interior hy hx ht.1 (sub_nonneg.mpr ht.2)
      (by ring)
  constructor
  · intro t ht
    have ht' : z t ∈ effectiveDomain f := interior_subset (hi t ht)
    have hd : f (z t) < ⊤ := ht'
    exact ⟨hi t ht,EReal.coe_toReal hd.ne (hf.1 _)⟩
  · have he (t : ℝ) : ∃ a : E, t ∈ Icc (0:ℝ) 1 → a ∈ SourceSubdifferential f (z t) := by
      by_cases ht : t ∈ Icc (0:ℝ) 1
      · obtain ⟨a,ha⟩ := subgradient_exists_of_domain_interior f hf hc _ (hi t ht)
        exact ⟨a,fun _ => ha⟩
      · exact ⟨0,fun h => (ht h).elim⟩
    exact Classical.axiomOfChoice he

end BanditRL.OnlineConvex
