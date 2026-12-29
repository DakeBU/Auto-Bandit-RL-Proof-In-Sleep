import BanditRLProof.OnlineRoundedPrice
import Tests.OnlineTargetBias
import Tests.OnlineRoundedBias
import Mathlib.Tactic

noncomputable section
namespace Tests.OnlineRoundedPriceCanary

open BanditRL.OnlineLower Tests.OnlineTargetBiasCanary Tests.OnlineRoundedBiasCanary

theorem ratio_one : 2*targetBias 4 1 / Real.sqrt 4 = 1 := by
  rw [first_target]
  norm_num

theorem exponent_three_halves : 2*targetBias 16 2^2/16 = 3/2 := by
  have h := target_exponent 16 2 (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem odd_quartic : (roundedBias 9 1:ℝ)^4/9^3 ≤ 1/16 := by
  simpa only [Nat.cast_ofNat] using quartic_cap 9 1 (by norm_num) (by norm_num)

theorem correction_fifth : Real.exp (31/160) ≤ 4/3 := by
  convert exp_correction using 2
  norm_num

theorem odd_exponential :
    Real.exp (2*(roundedBias 9 1:ℝ)^2/9 + 31/10*(roundedBias 9 1:ℝ)^4/9^3) ≤
      4/3 * Real.exp (2*targetBias 9 1^2/9) := by
  simpa only [Nat.cast_ofNat] using rounded_exponential 9 1 (by norm_num) (by norm_num)

theorem null_price :
    3*(0:ℝ)/2 * (2*(roundedBias 4 1:ℝ)/Real.sqrt 4+1) *
      Real.exp (2*(roundedBias 4 1:ℝ)^2/4 + 31/10*(roundedBias 4 1:ℝ)^4/4^3) ≤
        4*0 * (2*targetBias 4 1/Real.sqrt 4) * Real.exp (2*targetBias 4 1^2/4) := by
  simpa only [Nat.cast_ofNat] using rounded_price 4 1 (by norm_num) (by norm_num) 0 le_rfl

theorem positive_price :
    3*(7:ℝ)/2 * (2*(roundedBias 4 1:ℝ)/Real.sqrt 4+1) *
      Real.exp (2*(roundedBias 4 1:ℝ)^2/4 + 31/10*(roundedBias 4 1:ℝ)^4/4^3) ≤
        4*7 * (2*targetBias 4 1/Real.sqrt 4) * Real.exp (2*targetBias 4 1^2/4) := by
  simpa only [Nat.cast_ofNat] using rounded_price 4 1 (by norm_num) (by norm_num) 7 (by norm_num)

end Tests.OnlineRoundedPriceCanary
