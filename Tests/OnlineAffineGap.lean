import BanditRLProof.OnlineAffineGap

open BanditRL.OnlineBregman
open BanditRL.OnlineConvex

namespace Tests.OnlineAffineGapCanary

theorem constant_shift (x y : ℝ) :
    divergence (fun u : ℝ => u^2 + inner ℝ (0:ℝ) u + 7) x y =
      divergence (fun u => u^2) x y :=
  affine_gap (by fun_prop) 0 7 x

theorem linear_zero (g x y c : ℝ) :
    divergence (fun u => inner ℝ g u + c) x y = 0 := by
  simpa [divergence] using affine_gap (y := y) (differentiableAt_const (0:ℝ)) g c x

end Tests.OnlineAffineGapCanary
