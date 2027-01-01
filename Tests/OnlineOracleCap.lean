import BanditRLProof.OnlineOracleCap
import Tests.OnlineFixedPlayed
import Tests.OnlineFixedAbsorb
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace Tests.OnlineOracleCapCanary

open BanditRL.OnlineSmallLoss Tests.OnlineFixedPlayedCanary Tests.OnlineFixedAbsorbCanary

theorem zero_cap (α : ℝ) : fixedOracle 2 0 α = 1/4 := by norm_num [fixedOracle]

theorem below_threshold : fixedOracle 2 1 1 = 1/4 := by norm_num [fixedOracle]

theorem at_threshold : fixedOracle 2 4 1 = 1/4 := by norm_num [fixedOracle]

theorem above_threshold : fixedOracle 2 16 1 = 1/8 := by norm_num [fixedOracle]

theorem wrong_zero : min ((1:ℝ)/Real.sqrt (2*2*0)) (1/(2*2)) < fixedOracle 2 0 1 := by
  rw [zero_cap]
  norm_num

theorem negative_input_gap :
    2 * fixedOracle 2 1 1 * 2 * 1 + (-1) / fixedOracle 2 1 1 ≤
      max (((-1:ℝ)/1 + 1) * Real.sqrt (2*2*1)) (2*2*(-1 + 1^2)) :=
  oracle_envelope 2 1 1 (-1) (by norm_num) zero_le_one zero_lt_one

end Tests.OnlineOracleCapCanary
