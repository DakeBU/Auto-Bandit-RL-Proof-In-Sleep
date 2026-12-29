import Mathlib.Topology.MetricSpace.CoveringNumbers

/-!
Agarwal et al., June 27, 2026. Definition A.12, p. 193. Centers of a cover may be external. Minimization
requires internal centers. Extended naturals identify all infinite sizes.
-/

open Set Metric
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.Covering

theorem internal_cover :
  ∀ {E : Type*} [MetricSpace E] (F : Set E) (ε : ℝ≥0),
    (∀ N : Set E, IsCover ε F N ↔ ∀ x ∈ F, ∃ y ∈ N, dist x y ≤ (ε : ℝ)) ∧
    IsLeast {k : ℕ∞ | ∃ N : Set E, N ⊆ F ∧ IsCover ε F N ∧ N.encard = k}
      (coveringNumber ε F) := by
  intro E inst F ε
  constructor
  · intro N
    rw [isCover_iff_subset_iUnion_closedBall]
    simp only [Set.subset_def,Set.mem_iUnion,exists_prop,Metric.mem_closedBall]
  constructor
  · by_cases h : coveringNumber ε F = ⊤
    · refine ⟨F,Set.Subset.rfl,by simp,?_⟩
      exact (le_antisymm (h.symm ▸ le_top) (coveringNumber_le_encard_self F))
    obtain ⟨C,hC,_,hc,he⟩ := exists_set_encard_eq_coveringNumber h
    exact ⟨C,hC,hc,he⟩
  · rintro _ ⟨C,hC,hc,rfl⟩
    exact hc.coveringNumber_le_encard hC

end BanditRLProof.RL.Covering
