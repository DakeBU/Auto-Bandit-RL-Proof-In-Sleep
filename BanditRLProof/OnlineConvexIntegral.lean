import BanditRLProof.OnlineSupportIntegral
import BanditRLProof.OnlineInteriorSegment

/-!
Orabona, arXiv 1912.13213v10, Theorem A.1, p. 291, attributed to Hiriart-Urruty and Lemaréchal (2004).
Integrate the projection of any subgradient selection along the segment.
-/

open MeasureTheory Set Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem support_line {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (x y : E) (g : ℝ → E)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, ((f (t • y + (1-t) • x)).toReal : EReal) =
      f (t • y + (1-t) • x))
    (hg : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ SourceSubdifferential f (t • y + (1-t) • x)) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      (f (s • y + (1-s) • x)).toReal + inner ℝ (g s) (y-x) * (t-s) ≤
        (f (t • y + (1-t) • x)).toReal := by
  intro s hs t ht
  have h := hg s hs (t • y + (1-t) • x)
  have hd : t • y + (1-t) • x - (s • y + (1-s) • x) = (t-s) • (y-x) := by module
  rw [hd,real_inner_smul_right,mul_comm,← hf s hs,← hf t ht,← EReal.coe_add,
    EReal.coe_le_coe_iff] at h
  exact h

theorem segment_difference :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal), SourceProper f → IsConvexExtended f →
    ∀ x y : E, x ∈ interior (effectiveDomain f) → y ∈ interior (effectiveDomain f) →
    let z := fun t : ℝ => t • y + (1-t) • x
    ∀ g : ℝ → E, (∀ t ∈ Icc (0:ℝ) 1, g t ∈ SourceSubdifferential f (z t)) →
    let u := fun t : ℝ => (f (z t)).toReal
    let v := fun t : ℝ => inner ℝ (g t) (y-x)
    {t ∈ Icc (0:ℝ) 1 | ¬ HasDerivAt u (v t) t}.Countable ∧
    IntervalIntegrable v volume 0 1 ∧
    (f y).toReal - (f x).toReal = (∫ t in (0:ℝ)..1, v t) ∧
    f y - f x = ((∫ t in (0:ℝ)..1, v t : ℝ) : EReal) := by
  intro E _ _ _ f hf hc x y hx hy z g hg u v
  have hfin (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (u t : EReal) = f (z t) :=
    ((interior_segment f hf hc x y hx hy).1 t ht).2
  have hs : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t :=
    support_line f x y g hfin hg
  obtain ⟨hi,he⟩ := support_integral u v hs
  have hx' : z 0 = x := by simp [z]
  have hy' : z 1 = y := by simp [z]
  refine ⟨support_exceptions u v hs,hi,?_,?_⟩
  · simpa only [u,hx',hy'] using he
  · rw [← he,EReal.coe_sub,hfin 1 (right_mem_Icc.mpr zero_le_one),
      hfin 0 (left_mem_Icc.mpr zero_le_one),hx',hy']

end BanditRL.OnlineConvex
