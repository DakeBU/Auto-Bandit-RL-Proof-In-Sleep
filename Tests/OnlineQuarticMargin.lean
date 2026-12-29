import BanditRLProof.OnlineQuarticMargin
import Tests.OnlineFairEntropy
import Mathlib.Tactic

open BanditRLProof.KLUCB
noncomputable section
namespace Tests.OnlineQuarticMarginCanary

open BanditRL.OnlineBinomial Tests.OnlineFairEntropyCanary

theorem increasing_slope : 0 < deriv quarticSlope (3/4) := by
  rw [(quartic_slope_deriv _ (by constructor <;> norm_num)).deriv]
  norm_num

theorem decreasing_slope : deriv quarticSlope (15/16) < 0 := by
  rw [(quartic_slope_deriv _ (by constructor <;> norm_num)).deriv]
  norm_num

theorem endpoint_margin :
    quarticMargin 1 = 111/160 - Real.log 2 ∧ 0 < quarticMargin 1 := by
  rw [quarticMargin, Real.binEntropy_one]
  constructor
  · ring
  · linarith only [Real.log_two_lt_d9]

theorem edge_nonnegative : 0 ≤ quarticMargin (15/16) := by
  exact quartic_margin_nonneg _ (by constructor <;> norm_num)

end Tests.OnlineQuarticMarginCanary
