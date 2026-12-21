import BanditRLProof.OnlineMirrorBoundary

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorBoundaryCanary

theorem interior_failure :
    ¬ mirrorCandidates splitPenalty (Ici 0) 1 1 1 ⊆ interior (Ici (0:ℝ)) := by
  have h := local_boundary.2.2.2.2.2.2.2.2
  rw [h.1]
  exact fun he => h.2 (he (Set.mem_singleton 0))

theorem first_admissible :
    mirrorCandidates splitPenalty {1} 1 1 1 ⊆ interior (Ici (0:ℝ)) := by
  rw [local_boundary.2.2.2.2.2.2.2.1]
  simp

end Tests.OnlineMirrorBoundaryCanary
