import BanditRLProof.OnlineMirrorUpdate

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRL.OnlineBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorUpdateCanary

theorem singleton_domain :
    effectiveDomain (restrictedPenalty ({0} : Set ℝ) (fun y => y^2)) = {0} :=
  restricted_domain _ _

theorem boundary_update :
    (1 : ℝ) ∈ SourceSubdifferential
      (restrictedPenalty (Set.Icc (0:ℝ) 1) (fun _ => 0)) 1 := by
  have eq := (mirror_support (show (0:ℝ) ∈ Set.Icc 0 1 by simp)
    (differentiableAt_const (0:ℝ)) one_pos (-1) 1).mp
  rw [show gradient (fun _ : ℝ => (0:ℝ)) 0 - (1:ℝ) • (-1:ℝ) = 1 from by simp [gradient]] at eq
  apply eq
  refine ⟨by simp,?_⟩
  intro y hy
  change inner ℝ (-1:ℝ) 1 + _ ≤ inner ℝ (-1:ℝ) y + _
  have pair (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
  simpa [divergence,pair] using hy.2

end Tests.OnlineMirrorUpdateCanary
