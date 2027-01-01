import BanditRLProof.OnlineLocalNorms

/-!
Orabona, arXiv 1912.13213v10, Page 64. Localize the two applications of Rolle to a segment. A derivative
at the far endpoint is unnecessary if the line restriction is continuous there.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem line_remainder_on (f p q : ℝ → ℝ)
    (hf : ContinuousWithinAt f (Icc 0 1) 1)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (p t) t)
    (hq : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt p (q t) t) :
    ∃ t ∈ Ioo (0:ℝ) 1, f 1 - f 0 - p 0 = q t / 2 := by
  let a := f 1 - f 0 - p 0
  let b (t : ℝ) := f t - p 0 * t - a * t^2
  let c (t : ℝ) := p t - p 0 - (2*a)*t
  have hb (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt b (c t) t := by
    convert ((hp t ht).sub ((hasDerivAt_id' t).const_mul (p 0))).sub
      (((hasDerivAt_id' t).pow 2).const_mul a) using 1
    simp [c]
    ring
  have hc (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt c (q t - 2*a) t := by
    simpa [c] using ((hq t ht).sub_const (p 0)).sub ((hasDerivAt_id' t).const_mul (2*a))
  have e : b 0 = b 1 := by simp [b,a]
  have hbc : ContinuousOn b (Icc 0 1) := by
    intro t ht
    rcases ht.2.eq_or_lt with h|h
    · subst t
      exact (hf.sub (continuousWithinAt_const.mul continuousWithinAt_id)).sub
        (continuousWithinAt_const.mul (continuousWithinAt_id.pow 2))
    exact (hb t ⟨ht.1,h⟩).continuousAt.continuousWithinAt
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_zero (f' := c) zero_lt_one hbc e
    (fun t ht => hb t ⟨ht.1.le,ht.2⟩)
  have d : c 0 = c u := by rw [he]; simp [c]
  obtain ⟨t,ht,he'⟩ := exists_hasDerivAt_eq_zero (f' := fun v => q v - 2*a) hu.1
    (fun v hv => (hc v ⟨hv.1,hv.2.trans_lt hu.2⟩).continuousAt.continuousWithinAt) d
    (fun v hv => hc v ⟨hv.1.le,hv.2.trans hu.2⟩)
  refine ⟨t,⟨ht.1,ht.2.trans hu.2⟩,?_⟩
  change a = q t / 2
  linarith

theorem segment_remainder_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {U : Set E} (ho : IsOpen U)
    (hd : DifferentiableOn ℝ ψ U) (hd' : DifferentiableOn ℝ (gradient ψ) U)
    {x y : E} (hx : x ∈ U) (hseg : openSegment ℝ x y ⊆ U)
    (hc : ContinuousWithinAt (ψ ∘ fun t : ℝ => x + t • (y-x)) (Icc 0 1) 1) :
    ∃ z ∈ openSegment ℝ x y, z ∈ U ∧
      divergence ψ y x = inner ℝ (y-x) (fderiv ℝ (gradient ψ) z (y-x)) / 2 := by
  let d := y - x
  let l (t : ℝ) := x + t • d
  let p (t : ℝ) := inner ℝ (gradient ψ (l t)) d
  let q (t : ℝ) := inner ℝ d (fderiv ℝ (gradient ψ) (l t) d)
  have hl (t : ℝ) : HasDerivAt l d t := by
    simpa [l] using ((hasDerivAt_id' t).smul_const d).const_add x
  have hlseg (t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) : l t ∈ openSegment ℝ x y := by
    refine ⟨1-t,t,sub_pos.mpr ht.2,ht.1,by ring,?_⟩
    dsimp [l,d]
    module
  have hlU (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : l t ∈ U := by
    rcases ht.1.eq_or_lt with e|h
    · subst t
      simpa [l] using hx
    exact hseg (hlseg t ⟨h,ht.2⟩)
  have hp (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt (ψ ∘ l) (p t) t := by
    have hψ := hd.differentiableAt (ho.mem_nhds (hlU t ht))
    have h := hψ.hasFDerivAt.comp_hasDerivAt t (hl t)
    rw [hψ.hasGradientAt.fderiv_apply] at h
    exact h
  have hq (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt p (q t) t := by
    have hψ := hd'.differentiableAt (ho.mem_nhds (hlU t ht))
    have h := hψ.hasFDerivAt.comp_hasDerivAt t (hl t)
    have H := h.inner ℝ (hasDerivAt_const t d)
    rw [inner_zero_right,zero_add,real_inner_comm d] at H
    exact H
  obtain ⟨t,ht,h⟩ := line_remainder_on (ψ ∘ l) p q hc hp hq
  refine ⟨l t,hlseg t ht,hseg (hlseg t ht),?_⟩
  have h0 : l 0 = x := by simp [l]
  have h1 : l 1 = y := by simp [l,d]
  rw [divergence_eq_gradient _ _ _ (hd.differentiableAt (ho.mem_nhds hx))]
  simp only [Function.comp_apply,p,h0,h1] at h
  exact h

theorem open_remainder :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (U : Set E), IsOpen U → Convex ℝ U →
    DifferentiableOn ℝ ψ U → DifferentiableOn ℝ (gradient ψ) U →
    ∀ x ∈ U, ∀ y ∈ U, ∃ z ∈ openSegment ℝ x y, z ∈ U ∧
      divergence ψ y x = inner ℝ (y-x) (fderiv ℝ (gradient ψ) z (y-x)) / 2 := by
  intro E inst ip fd ψ U ho hv hd hd' x hx y hy
  refine segment_remainder_on ho hd hd' hx (hv.openSegment_subset hx hy) ?_
  have hc : ContinuousAt (fun t : ℝ => x + t • (y-x)) 1 := by fun_prop
  apply ContinuousAt.continuousWithinAt
  exact ContinuousAt.comp (hd.continuousOn.continuousAt (ho.mem_nhds (by simpa using hy))) hc

end BanditRL.OnlineConvex
