import BanditRLProof.OnlineMirrorBound

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorBoundCanary

theorem scalar_penalty :
    inner ℝ ((1:ℝ) • (1:ℝ)) (-(-1:ℝ)) - 1/2 ≤ 1/2 := by
  have hp : normLaw (fun z : ℝ => ‖z‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a z => norm_smul a z,norm_add_le⟩
  have h := dual_penalty hp 1 (-1) one_pos one_pos (r := 1/2) (by norm_num)
  rw [euclidean_dual] at h
  simpa using h

theorem unchanged (x g : ℝ) (η : ℝ) (hη : 0 < η) :
    0 ≤ inner ℝ (η • g + gradient (fun z => z^2/2) x - gradient (fun z => z^2/2) x) (x-x) := by
  have hd : DifferentiableAt ℝ (fun z : ℝ => z^2/2) x := by fun_prop
  have h : x ∈ mirrorCandidates (fun z => z^2/2) {x} η g x := by
    refine ⟨rfl,?_⟩
    intro y hy
    exact le_of_eq (congrArg (fun z => inner ℝ g z + (1/η)*divergence (fun v => v^2/2) z x)
      (Set.mem_singleton_iff.mp hy).symm)
  exact (mirror_variation (convex_singleton x) hd hd hη h (Set.mem_singleton x)).1

end Tests.OnlineMirrorBoundCanary
