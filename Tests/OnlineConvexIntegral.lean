import BanditRLProof.OnlineConvexIntegral

open MeasureTheory Set Filter
open scoped Topology
open BanditRL.OnlineConvex

namespace Tests.OnlineConvexIntegralCanary

theorem arbitrary_pair (f : ℝ → EReal) (hp : SourceProper f) (hc : IsConvexExtended f)
    (x y : ℝ) (hx : x ∈ interior (effectiveDomain f)) (hy : y ∈ interior (effectiveDomain f))
    (g h : ℝ → ℝ)
    (hg : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ SourceSubdifferential f (t • y + (1-t) • x))
    (hh : ∀ t ∈ Icc (0:ℝ) 1, h t ∈ SourceSubdifferential f (t • y + (1-t) • x)) :
    (∫ t in (0:ℝ)..1, inner ℝ (g t) (y-x)) = ∫ t in (0:ℝ)..1, inner ℝ (h t) (y-x) :=
  (segment_difference f hp hc x y hx hy g hg).2.2.1.symm.trans
    (segment_difference f hp hc x y hx hy h hh).2.2.1

theorem zero_length (f : ℝ → EReal) (hp : SourceProper f) (hc : IsConvexExtended f)
    (hx : (0:ℝ) ∈ interior (effectiveDomain f))
    (g : ℝ → ℝ) (hg : ∀ t ∈ Icc (0:ℝ) 1, g t ∈ SourceSubdifferential f 0) :
    f 0 - f 0 = 0 := by
  simpa using (segment_difference f hp hc 0 0 hx hx g (by simpa using hg)).2.2.2

end Tests.OnlineConvexIntegralCanary
