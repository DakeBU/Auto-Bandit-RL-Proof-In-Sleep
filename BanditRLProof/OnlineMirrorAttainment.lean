import BanditRLProof.OnlineMirrorInterior
import BanditRLProof.OnlineStrongGap

/-!
Orabona, arXiv 1912.13213v10, Lemma 6.10, pp. 66–67. The objective has a unique minimizer, which is interior.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

/-- Add a closed extension from X and strong convexity on V in the given norm. -/
def mirrorModel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ψ : E → ℝ) (X V : Set E) (μ : ℝ) : Prop :=
  mirrorDomain ψ X V ∧ normLaw p ∧ 0 < μ ∧ SourceClosed (restrictedPenalty X ψ) ∧
    ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2

theorem step_ready :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ψ : E → ℝ) (X V : Set E) (μ : ℝ), mirrorModel p ψ X V μ →
    ∀ x ∈ V ∩ interior X, ∀ η : ℝ, 0 < η → ∀ g : E,
      ∃ z ∈ V ∩ interior X, mirrorCandidates ψ V η g x = {z} := by
  intro E inst ip fd p ψ X V μ m x hx η hη g
  obtain ⟨h,hp,hm,hc,hj⟩ := id m
  have hd := h.2.1.differentiableAt (isOpen_interior.mem_nhds hx.2)
  obtain ⟨_,_,hn,hV,hv,hsub,_⟩ := h
  obtain ⟨hf,hconv,hq⟩ := restriction_geometry hp hn hv hm hj
  have closed := restriction_closed ψ hsub hV hc
  obtain ⟨w,hw,_,_⟩ := nearby_support hf closed hconv (restricted_eq _ _ hx.1) zero_lt_one
  let f := restrictedPenalty V ψ
  let u := gradient ψ x - η • g
  have contact (z : E) :
      z ∈ mirrorCandidates ψ V η g x ↔ u ∈ SourceSubdifferential f z :=
    mirror_support hx.1 hd hη g z
  obtain ⟨z,hz,uniq⟩ := (tilted_maximum hp f μ hf closed hconv hm ⟨w,hw⟩ hq u).2
  have hz' := ((contact z).trans (support_iff_tilt hf z u)).mpr hz
  refine ⟨z,⟨hz'.1,step_interior m.1 hx hη hz'⟩,?_⟩
  ext y
  rw [Set.mem_singleton_iff]
  exact ⟨fun hy => uniq y (((contact y).trans (support_iff_tilt hf y u)).mp hy),
    fun he => he.symm ▸ hz'⟩

end BanditRL.OnlineConvex
