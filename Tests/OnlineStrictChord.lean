import BanditRLProof.OnlineStrictChord

open BanditRL.OnlineBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineStrictChordCanary

theorem singleton_strict (ψ : ℝ → ℝ) (x : ℝ) :
    StrictConvexOn ℝ {x} ψ := by
  apply (chord_iff (convex_singleton x) ψ).mpr
  intro y hy z hz hne
  exact (hne ((Set.mem_singleton_iff.mp hy).trans (Set.mem_singleton_iff.mp hz).symm)).elim

theorem endpoint_test (ψ : ℝ → ℝ) (hs : StrictConvexOn ℝ (Set.Icc 0 1) ψ)
    (hd : DifferentiableAt ℝ ψ 0) : 0 < divergence ψ 1 0 := by
  obtain ⟨_,hn,he,_⟩ := (strict_tangent _ _ (convex_Icc 0 1)).2 hs 1 (by simp) 0 (by simp) hd
  exact hn.lt_of_ne (Ne.symm (mt he.mp one_ne_zero))

end Tests.OnlineStrictChordCanary
