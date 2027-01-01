import BanditRLProof.OnlineFenchelShape

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelShapeCanary

theorem open_halfline :
    let f := extendedIndicator (Set.Ioi (0 : ℝ))
    SourceClosed (fenchelConjugate f) ∧ IsConvexExtended (fenchelConjugate f) ∧
      SourceProper (fenchelConjugate f) := by
  intro f
  have hv : IsConvexExtended f := (convex_indicator_iff _).mpr (convex_Ioi _)
  have hp : SourceProper f := (sourceProper_indicator_iff _).mpr ⟨1,by norm_num⟩
  exact ⟨(fenchel_shape f).1,(fenchel_shape f).2,(fenchel_proper f hv).mpr hp⟩

theorem empty_domain :
    ¬SourceProper (fenchelConjugate (extendedIndicator (∅ : Set ℝ))) := by
  rw [fenchel_proper _ ((convex_indicator_iff (∅ : Set ℝ)).mpr convex_empty),sourceProper_indicator_iff]
  simp

end Tests.OnlineFenchelShapeCanary
