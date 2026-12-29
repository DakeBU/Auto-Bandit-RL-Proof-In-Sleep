import BanditRLProof.OnlineFenchelContact

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelContactCanary

theorem excluded_point (u : ℝ) :
    let f := extendedIndicator ({0} : Set ℝ)
    u ∉ SourceSubdifferential f 1 ∧
      f 1 + fenchelConjugate f u ≠ (inner ℝ u (1 : ℝ) : EReal) := by
  intro f
  have hp : SourceProper f := (sourceProper_indicator_iff _).mpr (Set.singleton_nonempty 0)
  have hn : u ∉ SourceSubdifferential f 1 := by
    intro h
    have hi := subgradient_point_finite f hp 1 u h
    simp [effectiveDomain_indicator,f] at hi
  have hc := fenchel_contact f hp 1 u
  exact ⟨hn,mt (hc.2.1.trans hc.2.2).mpr hn⟩

theorem all_normals (u : ℝ) :
    let f := extendedIndicator ({0} : Set ℝ)
    (0:ℝ) ∈ SourceSubdifferential (fenchelConjugate f) u := by
  intro f
  have hp : SourceProper f := (sourceProper_indicator_iff _).mpr (Set.singleton_nonempty 0)
  have hc : SourceClosed f := (sourceClosed_indicator_iff _).mpr isClosed_singleton
  have hv : IsConvexExtended f := (convex_indicator_iff _).mpr (convex_singleton _)
  apply (fenchel_exchange f hp hc hv 0 u).mp
  intro y
  by_cases h : y = 0 <;> simp [f,extendedIndicator,h]

end Tests.OnlineFenchelContactCanary
