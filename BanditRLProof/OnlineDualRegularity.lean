import BanditRLProof.OnlineDualInvolution
import BanditRLProof.OnlineFenchelTilt
import BanditRLProof.OnlineSmoothRelative
import BanditRLProof.OnlineSubgradientDifferentiability
import Mathlib.Analysis.Calculus.Gradient.Basic

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.26, p. 73. From global quadratic supports obtain differentiability,
the inverse relation with supporting vectors and the exact reciprocal modulus.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

/-- A finite conjugate with globally smooth real values in the dual norm of p. -/
def smoothConjugate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (μ : ℝ) : Prop :=
  (∀ u, ∃ a : ℝ, fenchelConjugate f u = (a : EReal)) ∧
  smoothRelative (dualSize p) (fun u => (fenchelConjugate f u).toReal) Set.univ (1/μ)

theorem dual_regularity :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (f : E → EReal) (μ : ℝ),
    SourceProper f → SourceClosed f → IsConvexExtended f → 0 < μ →
    (∃ x, (SourceSubdifferential f x).Nonempty) →
    quadraticSupports p f μ →
      smoothConjugate p f μ ∧ ∀ u x : E, (u ∈ SourceSubdifferential f x ↔
        HasGradientAt (fun v => (fenchelConjugate f v).toReal) x u) := by
  intro E inst ip fd p hp f μ hf hcl hv hm he hq
  have tilt := tilted_maximum hp f μ hf hcl hv hm he hq
  let h := fun u => (fenchelConjugate f u).toReal
  have grad (u : E) : ∃ x : E, u ∈ SourceSubdifferential f x ∧ HasGradientAt h x u := by
    obtain ⟨hu,x,hx,uniq⟩ := tilt u
    have hs := (support_iff_tilt hf x u).mpr hx
    refine ⟨x,hs,singleton_subdifferential_hasGradientAt _ (fenchel_shape f).2 u hu x ?_⟩
    ext y
    rw [← fenchel_exchange f hf hcl hv,Set.mem_singleton_iff]
    exact ⟨fun hy => uniq y ((support_iff_tilt hf y u).mp hy),fun hxy => hxy.symm ▸ hs⟩
  constructor
  · refine ⟨fun u => (tilt u).1,by positivity,⟨Set.univ,isOpen_univ,Set.Subset.rfl,?_⟩,?_⟩
    · intro u _
      obtain ⟨x,_,hx⟩ := grad u
      exact hx.differentiableAt.differentiableWithinAt
    · intro u _ v _
      obtain ⟨x,hx,hxu⟩ := grad u
      obtain ⟨y,hy,hyv⟩ := grad v
      change supportValue _ (fun w => fderiv ℝ h u w - fderiv ℝ h v w) ≤ _
      rw [hxu.hasFDerivAt.fderiv,hyv.hasFDerivAt.fderiv]
      have hd : (fun w => (InnerProductSpace.toDual ℝ E x) w -
          (InnerProductSpace.toDual ℝ E y) w) = fun w => inner ℝ (x-y) w := by
        funext w
        rw [inner_sub_left]
        rfl
      rw [hd]
      change dualSize (dualSize p) (x-y) ≤ _
      rw [dual_involution hp]
      exact support_distance hp hf hm hq hx hy
  · intro u x
    obtain ⟨y,hy,hgy⟩ := grad u
    constructor
    · intro hx
      have ht := (tilt u).2.unique ((support_iff_tilt hf x u).mp hx)
        ((support_iff_tilt hf y u).mp hy)
      exact ht.symm ▸ hgy
    · intro hx
      exact (hx.unique hgy).symm ▸ hy

end BanditRL.OnlineConvex
