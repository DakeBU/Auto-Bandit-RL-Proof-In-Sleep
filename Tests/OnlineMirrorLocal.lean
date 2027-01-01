import BanditRLProof.OnlineMirrorBoundary
import BanditRLProof.OnlineMirrorLocal

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorLocalCanary

theorem boundary_step :
    ∃ z ∈ openSegment ℝ (1:ℝ) 1, ∃ w ∈ openSegment ℝ (1:ℝ) 0,
      z ∈ Ioi 0 ∧ w ∈ Ioi 0 ∧
      (1:ℝ) * inner ℝ (1:ℝ) ((1:ℝ)-1) ≤
        divergence splitPenalty 1 1 - divergence splitPenalty 1 1 +
          1^2 * min (localCost splitPenalty 1 z) (localCost splitPenalty 1 w) := by
  obtain ⟨hc,_,_,hm,hd,hp,hx,hy,hw,_⟩ := local_boundary
  obtain ⟨z,hz,w,hw',hi,hj,hu⟩ := local_mirror splitPenalty (Ici 0) {1} hc hm
    hd.differentiableOn (fun z _ => hp z) 1 hx 1 one_pos 1 1 (by rw [hy]; exact rfl)
      0 (by rw [hw]; exact rfl)
  exact ⟨z,hz,w,hw',by simpa using hi,by simpa using hj,(hu 1 rfl).2⟩

theorem boundary_gain :
    inner ℝ ((1:ℝ) • (1:ℝ)) ((1:ℝ)-1) - divergence splitPenalty 1 1 ≤
      inner ℝ ((1:ℝ) • (1:ℝ)) ((1:ℝ)-0) - divergence splitPenalty 0 1 := by
  apply mirror_gain_on (X := Ici 0) one_pos (by simp)
  rw [local_boundary.2.2.2.2.2.2.2.2.1]
  exact rfl

end Tests.OnlineMirrorLocalCanary
