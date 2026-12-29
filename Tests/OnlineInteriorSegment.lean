import BanditRLProof.OnlineInteriorSegment

open Set
open BanditRL.OnlineConvex

namespace Tests.OnlineInteriorSegmentCanary

theorem at_midpoint (f : ℝ → EReal) (hp : SourceProper f) (hc : IsConvexExtended f)
    (hx : (0:ℝ) ∈ interior (effectiveDomain f)) (hy : (1:ℝ) ∈ interior (effectiveDomain f)) :
    ((f (1/2)).toReal : EReal) = f (1/2) := by
  simpa using ((interior_segment f hp hc 0 1 hx hy).1 (1/2) (by constructor <;> norm_num)).2

theorem repeated_point (f : ℝ → EReal) (hp : SourceProper f) (hc : IsConvexExtended f)
    (hx : (0:ℝ) ∈ interior (effectiveDomain f)) :
    ∃ g : ℝ → ℝ, ∀ t ∈ Icc (0:ℝ) 1, g t ∈ SourceSubdifferential f 0 := by
  simpa using (interior_segment f hp hc 0 0 hx hx).2

end Tests.OnlineInteriorSegmentCanary
