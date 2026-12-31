import BanditRLProof.OnlineScaledFee

namespace Tests.OnlineScaledFeeCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy

theorem signs_at_cap : scaledFee (1/5) 1 1 = 6/5 ∧ scaledFee (1/5) 1 (-1) = -4/5 := by
  norm_num [scaledFee]

theorem exact_envelope :
    |scaledFee (1/5) 1 1| ≤ |(1:ℝ)| * (1 + 1/5) :=
  scale_shift_size (by norm_num) one_pos (by norm_num)

theorem unshifted_case (c g : ℝ) (hc : 0 < c) (hg : |g| ≤ c) :
    |scaledFee 0 c g| ≤ |g| := by
  simpa using scale_shift_size le_rfl hc hg

theorem logarithm_at_cap : (-1/5 : ℝ) - (1/5)^2 ≤ Real.log (4/5) := by
  convert scale_log_floor (a:=1/5) (by norm_num) using 1 <;> norm_num

theorem negative_charge :
    (1/5:ℝ) * (-1) * 1 - 1/5 * scaledFee (1/5) 1 (-1) * 2 ≤
      1 * (2 * Real.log (2/1) - 2 + 1) :=
  scale_move_charge (by norm_num) le_rfl one_pos (by norm_num) one_pos (by norm_num)

theorem large_rate_fails :
    ¬ ((1:ℝ) * 1 * 1 - 1 * scaledFee 1 1 1 * Real.exp (-2) ≤
      1 * (Real.exp (-2) * Real.log (Real.exp (-2)/1) - Real.exp (-2) + 1)) := by
  norm_num [scaledFee,Real.log_exp]
  linarith [Real.exp_pos (-2)]

end Tests.OnlineScaledFeeCanary
