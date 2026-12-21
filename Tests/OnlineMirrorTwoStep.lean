import BanditRLProof.OnlineMirrorTwoStep

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRL.OnlineBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorTwoStepCanary

theorem linear_shift (u : ℝ) :
    inner ℝ (0:ℝ) u + divergence (fun _ => 0) u 0 -
      (inner ℝ (0:ℝ) 0 + divergence (fun _ : ℝ => 0) 0 0) =
      divergence (fun _ => 0) u 0 := by
  refine interior_difference (X := Set.univ) 0 0 (w := (0:ℝ)) (by simp) (differentiableAt_const _) ?_ u
  intro y _
  simp [divergence]

theorem no_move (ψ : ℝ → ℝ) (hs : StrictConvexOn ℝ Set.univ ψ)
    (hd : DifferentiableOn ℝ ψ (interior Set.univ))
    (hc : SourceClosed (restrictedPenalty Set.univ
      (fun z => inner ℝ ((1:ℝ) • (0:ℝ)) z + divergence ψ z 0)))
    (hm : IsMinOn (fun z => inner ℝ ((1:ℝ) • (0:ℝ)) z + divergence ψ z 0) Set.univ 0) :
    (∃! z, z ∈ bregmanProjection ψ {0} 0) :=
  (two_step_update ψ Set.univ {0} hs hd (Set.singleton_nonempty 0) (Set.subset_univ _)
    isClosed_singleton (convex_singleton _) 0 rfl (by simp) 1 one_pos 0 hc 0 (by simp) hm).1

end Tests.OnlineMirrorTwoStepCanary
