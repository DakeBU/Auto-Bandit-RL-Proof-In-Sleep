import BanditRLProof.OnlineTaylorSegment
import BanditRLProof.OnlineMirrorUpdate

/-!
Orabona, arXiv 1912.13213v10, Page 78, a boundary case in the proof of Lemma 6.32. A supporting
vector at the far endpoint suffices for a Taylor witness in the interior.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem support_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {X : Set E} (hv : ConvexOn ℝ X ψ)
    {x y v : E} (hx : x ∈ X) (hy : y ∈ X)
    (hs : v ∈ SourceSubdifferential (restrictedPenalty X ψ) y) :
    ContinuousWithinAt (ψ ∘ fun t : ℝ => x + t • (y-x)) (Icc 0 1) 1 := by
  let l (t : ℝ) := x + t • (y-x)
  let a (t : ℝ) := ψ y + inner ℝ v (l t-y)
  let b (t : ℝ) := (1-t)*ψ x + t*ψ y
  have h1 : l 1 = y := by simp [l]
  have ha : ContinuousAt a 1 := by unfold a l; fun_prop
  have hb : ContinuousAt b 1 := by unfold b; fun_prop
  have ha' : Tendsto a (𝓝[Icc 0 1] (1:ℝ)) (𝓝 (ψ y)) := by
    simpa [a,h1] using ha.continuousWithinAt (s := Icc 0 1) |>.tendsto
  have hb' : Tendsto b (𝓝[Icc 0 1] (1:ℝ)) (𝓝 (ψ y)) := by
    simpa [b] using hb.continuousWithinAt (s := Icc 0 1) |>.tendsto
  have he (t : ℝ) : (1-t) • x + t • y = l t := by
    unfold l
    module
  change Tendsto (ψ ∘ l) (𝓝[Icc 0 1] 1) (𝓝 (ψ (l 1)))
  rw [h1]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ha' hb'
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hl := hv.1 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [he] at hl
    have h := hs (l t)
    rw [restricted_eq _ _ hy,restricted_eq _ _ hl,← EReal.coe_add,EReal.coe_le_coe_iff] at h
    exact h
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have h := hv.2 hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    rw [he] at h
    exact h

theorem endpoint_remainder :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X : Set E), ConvexOn ℝ X ψ →
    DifferentiableOn ℝ ψ (interior X) → DifferentiableOn ℝ (gradient ψ) (interior X) →
    ∀ x ∈ interior X, ∀ y ∈ X,
    (∃ v, v ∈ SourceSubdifferential (restrictedPenalty X ψ) y) →
    ∃ z ∈ openSegment ℝ x y, z ∈ interior X ∧
      divergence ψ y x = inner ℝ (y-x) (fderiv ℝ (gradient ψ) z (y-x)) / 2 := by
  intro E inst ip fd ψ X hv hd hd' x hx y hy hs
  obtain ⟨v,hv'⟩ := hs
  exact segment_remainder_on isOpen_interior hd hd' hx
    (hv.1.openSegment_interior_self_subset_interior hx hy)
    (support_continuous hv (interior_subset hx) hy hv')

end BanditRL.OnlineConvex
