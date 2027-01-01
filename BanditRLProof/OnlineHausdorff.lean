import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Orabona, arXiv 1912.13213v10, Definition A.2 and its Euclidean instance, p. 291. Use T2Space
for the separation of distinct points by disjoint open sets.
-/

open Set

noncomputable section

namespace BanditRL.OnlineConvex

theorem separation_open :
  ∀ (X : Type*) [TopologicalSpace X], T2Space X ↔
    ∀ x y : X, x ≠ y → ∃ U V : Set X,
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅ := by
  intro X _
  rw [t2Space_iff]
  constructor
  · intro h x y hxy
    obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := h hxy
    exact ⟨u,v,hu,hv,hx,hy,disjoint_iff_inter_eq_empty.mp hd⟩
  · intro h x y hxy
    obtain ⟨u,v,hu,hv,hx,hy,hd⟩ := h x y hxy
    exact ⟨u,v,hu,hv,hx,hy,disjoint_iff_inter_eq_empty.mpr hd⟩

theorem euclidean_open :
  ∀ (d : ℕ) (x y : EuclideanSpace ℝ (Fin d)), x ≠ y →
    ∃ U V : Set (EuclideanSpace ℝ (Fin d)),
      IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧ U ∩ V = ∅ := by
  intro d
  exact (separation_open (EuclideanSpace ℝ (Fin d))).mp inferInstance

end BanditRL.OnlineConvex
