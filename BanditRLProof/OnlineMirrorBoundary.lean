import BanditRLProof.OnlineLocalSplit
import BanditRLProof.OnlineMirrorInterior
import BanditRLProof.OnlineStrictChord

/-!
Orabona, arXiv 1912.13213v10, Page 78. Under (6.6) an attained update over the larger set X can be
on its boundary. This tests an intermediate inference in the proof of Lemma 6.32.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem local_boundary :
  let X := Set.Ici (0:ℝ)
  let V := ({1} : Set ℝ)
  let ψ := splitPenalty
  IsClosed X ∧ Convex ℝ X ∧ V ⊆ interior X ∧ mirrorDomain ψ X V ∧
  Differentiable ℝ (gradient ψ) ∧
  (∀ z u : ℝ, u ≠ 0 → 0 < inner ℝ u (fderiv ℝ (gradient ψ) z u)) ∧
  (1:ℝ) ∈ V ∩ interior X ∧
  mirrorCandidates ψ V 1 1 1 = {1} ∧ mirrorCandidates ψ X 1 1 1 = {0} ∧
  (0:ℝ) ∉ interior X := by
  let X := Set.Ici (0:ℝ)
  let V := ({1} : Set ℝ)
  let ψ := splitPenalty
  have hv : V ⊆ interior X := by simp [V,X]
  have hc : Convex ℝ X := convex_Ici _
  have hs : StrictConvexOn ℝ X ψ := by
    apply (chord_iff hc ψ).mpr
    intro x _ y _ hxy a ha ha'
    have h := mul_pos (mul_pos ha (sub_pos.mpr ha')) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    simp only [ψ,splitPenalty,smul_eq_mul]
    linarith only [h]
  have hm : mirrorDomain ψ X V :=
    ⟨hs,split_curved.1.differentiableOn,Set.singleton_nonempty 1,isClosed_singleton,
      convex_singleton 1,hv.trans interior_subset,Or.inr hv⟩
  refine ⟨isClosed_Ici,hc,hv,hm,split_curved.2.1,fun z => (split_curved.2.2 z).2,
    ⟨rfl, hv (Set.mem_singleton 1)⟩,?_,?_,by simp⟩
  · change mirrorCandidates ψ V 1 1 1 = {1}
    ext z
    simp only [mirrorCandidates,Set.mem_setOf_eq,V,Set.mem_singleton_iff,isMinOn_iff]
    refine ⟨And.left,?_⟩
    rintro rfl
    refine ⟨rfl,?_⟩
    intro y hy
    rw [hy]
  · change mirrorCandidates ψ X 1 1 1 = {0}
    have hid (u : ℝ) : inner ℝ (1:ℝ) u + (1/(1:ℝ))*divergence ψ u 1 = (u^2+1)/2 := by
      simpa only [one_smul,div_one,one_mul] using split_square u
    ext z
    simp only [mirrorCandidates,Set.mem_setOf_eq,Set.mem_singleton_iff,isMinOn_iff,hid]
    constructor
    · intro hz
      have h := hz.2 0 (show (0:ℝ) ∈ X by simp [X])
      nlinarith [sq_nonneg z]
    · rintro rfl
      exact ⟨by simp [X],fun y _ => by nlinarith [sq_nonneg y]⟩

end BanditRL.OnlineConvex
