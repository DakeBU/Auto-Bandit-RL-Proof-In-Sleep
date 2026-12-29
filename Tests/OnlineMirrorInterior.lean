import BanditRLProof.OnlineMirrorInterior

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineMirrorInteriorCanary

theorem subset_alternative (V : Set ℝ) (ψ : ℝ → ℝ) :
    mirrorInterior ψ Set.univ V :=
  Or.inr (by simp)

theorem right_ray (ψ : ℝ → ℝ) (V : Set ℝ) (h : mirrorInterior ψ (Set.Ici 0) V)
    (h0 : (0:ℝ) ∈ V) :
    Tendsto (fun a : ℝ => gradient ψ a) (𝓝[>] (0:ℝ)) atBot := by
  rcases h with steep | sub
  · have e := steep 0 (by simp) 1 (by simp)
    have pair (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
    simpa [pair] using e
  · have h' := sub h0
    simp at h'

end Tests.OnlineMirrorInteriorCanary
