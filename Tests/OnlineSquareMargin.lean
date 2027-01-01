import BanditRLProof.OnlineSquareMargin
import Tests.OnlineSmoothSelf
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineSquareMarginCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSmoothSelfCanary

theorem at_zero : HasDerivAt (fun x : ℝ => max x 0 ^ 2) 0 0 := by
  simpa using positive_square_derivative 0

theorem far_right : HasDerivAt (fun x : ℝ => max x 0 ^ 2) 6 3 := by
  convert positive_square_derivative 3 using 1
  norm_num

theorem far_left : HasDerivAt (fun x : ℝ => max x 0 ^ 2) 0 (-3) := by
  convert positive_square_derivative (-3) using 1
  norm_num

theorem unit_gradient : HasGradientAt (squareMargin (1 : ℝ)) 0 1 := by
  simpa using square_margin_gradient (1 : ℝ) 1

theorem deficit_gradient : HasGradientAt (squareMargin (2 : ℝ)) (-4) 0 := by
  convert square_margin_gradient (2 : ℝ) 0 using 1
  norm_num

theorem flat_side : squareMargin (1 : ℝ) 4 = 0 := by
  norm_num [squareMargin, sourceHinge, show inner ℝ (1:ℝ) 4 = 1*4 from RCLike.inner_apply' _ _]

end Tests.OnlineSquareMarginCanary
