import BanditRLProof.OnlineSquareScale

open scoped NNReal
open SignType
open BanditRL.OnlineConvex

namespace Tests.OnlineSquareScaleCanary

theorem at_scale_four (θ y : ℝ) :
    θ * (Real.sqrt 4 * y) - 2 * Real.exp ((Real.sqrt 4 * y)^2/(2*4)) =
      2 * (θ * y - Real.exp (y^2/2)) := by
  have h := (square_rescale 4 2 θ (by norm_num) (by norm_num)).2 y
  rw [show Real.sqrt 4 * θ / 2 = θ by
    rw [show Real.sqrt 4 = 2 by norm_num]
    ring] at h
  exact h

theorem stationary_zero (y : ℝ) (hy : y ≠ 0) : 1 < Real.exp (y^2/2) := by
  simpa using square_strict 0 y 0 (by simp) hy

end Tests.OnlineSquareScaleCanary
