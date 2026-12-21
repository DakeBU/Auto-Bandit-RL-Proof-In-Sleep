import BanditRLProof.OnlineMirrorAdaptive

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorAdaptiveCanary

theorem rate_jump :
    let η := mirrorRate (fun z : ℝ => ‖z‖) (fun i => if i = 0 then 0 else 1) 1 2
    η 0 = 1 ∧ η 1 = 2 := by
  simp only [mirrorRate, Finset.sum_range_succ, euclidean_dual]
  norm_num

theorem zero_diameter (g : ℕ → ℝ) (t : ℕ) :
    mirrorRate (fun z : ℝ => ‖z‖) g 3 0 t = 1 := by
  simp [mirrorRate]

end Tests.OnlineMirrorAdaptiveCanary
