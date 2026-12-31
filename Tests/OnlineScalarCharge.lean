import BanditRLProof.OnlineScalarCharge

namespace Tests.OnlineScalarChargeCanary

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

theorem left_of_zero (r : ℝ) (h : r ≤ -2) : 3 * r - r ^ 2 / 2 ≤ -8 := by
  have h' := charge_peak_le 3 1 (-2) (by norm_num) r (by simpa using h)
  norm_num at h'
  linarith

theorem active_cap :
    (3 : ℝ) * (1 / 2) - 2 / 2 * (1 / 2) ^ 2 = 5 / 4 := by
  convert charge_peak_eq 3 2 1 (by norm_num) using 1 <;> norm_num [min_def, max_def]

theorem free_peak :
    (2 : ℝ) * (2 / 3) - 3 / 2 * (2 / 3) ^ 2 = 2 / 3 := by
  convert charge_peak_eq 2 3 5 (by norm_num) using 1 <;> norm_num [min_def, max_def]

theorem negative_coefficient (a : ℝ) (ha : 0 < a) :
    ((-3:ℝ)^2 - max (-3 - (-2)) 0 ^ 2) / (2 * a) ≤ -3 / (2 * a) * min (-3) (2 * (-2)) :=
  charge_peak_bound _ _ _ ha

end Tests.OnlineScalarChargeCanary
