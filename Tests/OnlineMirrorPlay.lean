import Tests.OnlineMirrorAttainment
import BanditRLProof.OnlineMirrorPlay

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorPlayCanary

theorem horizon_zero (η g : ℕ → ℝ) :
    ∃ x, mirrorPlays (fun z : ℝ => z^2/2) Set.univ Set.univ 0 η g x 0 :=
  mirror_plays _ _ _ _ _ OnlineMirrorAttainmentCanary.real_model 0 (by simp)
    η g 0 (by simp)

theorem two_rounds (g : ℕ → ℝ) :
    ∃ x, mirrorPlays (fun z : ℝ => z^2/2) Set.univ Set.univ 0 (fun _ => 1) g x 2 :=
  mirror_plays _ _ _ _ _ OnlineMirrorAttainmentCanary.real_model 0 (by simp)
    (fun _ => 1) g 2 (fun _ _ => one_pos)

end Tests.OnlineMirrorPlayCanary
