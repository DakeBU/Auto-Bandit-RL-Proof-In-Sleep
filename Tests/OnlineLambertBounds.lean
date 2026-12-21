import BanditRLProof.OnlineLambertBounds

open Filter
open scoped NNReal
open BanditRL.OnlineConvex

namespace Tests.OnlineLambertBoundsCanary

theorem at_zero : (lambertW 0 : ℝ) = 0 := by
  have h := lambert_sandwich 0
  exact le_antisymm (by simpa using h.2) (lambertW 0).property

theorem strict_lower (x : ℝ≥0) (hx : 0 < x) :
    (6321/10000:ℝ) * Real.log ((x:ℝ)+1) < (lambertW x : ℝ) := by
  have ht : 0 < Real.log ((x:ℝ)+1) := Real.log_pos (by simpa using hx)
  linarith [lambert_two_thirds x]

end Tests.OnlineLambertBoundsCanary
