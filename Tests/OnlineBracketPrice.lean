import BanditRLProof.OnlineBracketPrice
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineBracketPriceCanary

open BanditRL.OnlineLower

theorem rounding_at_four :
    (2:ℝ)*3*targetBias 4 1*2 - 2*3*2 ≤ 2*3*roundedBias 4 1*2 :=
  rounded_gain 4 1 (by norm_num) (by norm_num) _ _ (by norm_num) (by norm_num)

theorem odd_remainder :
    (2:ℝ)*3*targetBias 9 1*2 - 2*3*2 = 6 := by
  norm_num [targetBias]

theorem zero_scale :
    2*3*targetBias 9 1*0 - 2*3*0 ≤ 2*3*roundedBias 9 1*(0:ℝ) :=
  rounded_gain 9 1 (by norm_num) (by norm_num) _ _ (by norm_num) le_rfl

theorem odd_cancel :
    lowerBracket 9 3 2 1 1 = 7-4*Real.exp (1/2) := by
  rw [bracket_cancel 9 (by decide) 3 2 1 1 (by norm_num)]
  norm_num [targetBias]
  ring

theorem odd_upper :
    lowerBracket 9 0 1 2 1 ≤
      2*0*roundedBias 9 1*1 -
      3*2/2 * (2*(roundedBias 9 1:ℝ)/Real.sqrt 9+1) *
        Real.exp (2*(roundedBias 9 1:ℝ)^2/9 + 31/10*(roundedBias 9 1:ℝ)^4/9^3) + 2 := by
  simpa only [Nat.cast_ofNat] using
    bracket_price 9 1 (by norm_num) (by norm_num) 0 1 2 le_rfl (by norm_num) (by norm_num)

end Tests.OnlineBracketPriceCanary
