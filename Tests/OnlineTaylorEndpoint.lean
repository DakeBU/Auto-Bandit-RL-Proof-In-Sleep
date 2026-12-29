import BanditRLProof.OnlineTaylorEndpoint

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineTaylorEndpointCanary

theorem ray_end {ψ : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) ψ)
    (hd : DifferentiableOn ℝ ψ (Ioi 0)) (hg : DifferentiableOn ℝ (gradient ψ) (Ioi 0))
    (hs : (0:ℝ) ∈ SourceSubdifferential (restrictedPenalty (Ici 0) ψ) 0) :
    ∃ z ∈ Ioi (0:ℝ), divergence ψ 0 1 =
      inner ℝ ((0:ℝ)-1) (fderiv ℝ (gradient ψ) z (0-1)) / 2 := by
  obtain ⟨z,_,hz,he⟩ := endpoint_remainder ψ (Ici 0) hc (by simpa using hd)
    (by simpa using hg) 1 (by simp) 0 (by simp) ⟨_,hs⟩
  exact ⟨z,by simpa using hz,he⟩

theorem segment_limit {ψ : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) ψ)
    (hs : (0:ℝ) ∈ SourceSubdifferential (restrictedPenalty (Ici 0) ψ) 0) :
    ContinuousWithinAt (fun t : ℝ => ψ (1-t)) (Icc 0 1) 1 := by
  simpa [Function.comp_def,smul_eq_mul,sub_eq_add_neg] using
    support_continuous hc (show (1:ℝ) ∈ Ici 0 by simp) (by simp) hs

end Tests.OnlineTaylorEndpointCanary
