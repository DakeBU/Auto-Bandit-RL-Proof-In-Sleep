import BanditRLProof.OnlineTaylorSegment

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineTaylorSegmentCanary

theorem same_point (x : ℝ) :
    ∃ z ∈ openSegment ℝ x x, z ∈ (Set.univ : Set ℝ) ∧
      divergence splitPenalty x x =
        inner ℝ (x-x) (fderiv ℝ (gradient splitPenalty) z (x-x)) / 2 :=
  open_remainder _ _ isOpen_univ convex_univ split_curved.1.differentiableOn
    split_curved.2.1.differentiableOn x (mem_univ _) x (mem_univ _)

theorem flat_line :
    ∃ t ∈ Ioo (0:ℝ) 1, (0:ℝ) - 0 - 0 = (fun _ : ℝ => (0:ℝ)) t / 2 :=
  line_remainder_on (fun _ => 0) (fun _ => 0) (fun _ => 0)
    continuousWithinAt_const (fun t _ => hasDerivAt_const t 0)
    (fun t _ => hasDerivAt_const t 0)

end Tests.OnlineTaylorSegmentCanary
