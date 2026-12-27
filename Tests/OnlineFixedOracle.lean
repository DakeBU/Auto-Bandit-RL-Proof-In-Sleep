import BanditRLProof.OnlineFixedOracle
import Tests.OnlineFixedPlayed
import Tests.OnlineFixedAbsorb
import Tests.OnlineOracleCap
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace Tests.OnlineFixedOracleCanary

open BanditRL.OnlineSmallLoss Tests.OnlineFixedPlayedCanary Tests.OnlineFixedAbsorbCanary Tests.OnlineOracleCapCanary

open Tests.OnlineSelfBoundedCanary Tests.OnlinePlayedEnergyCanary

theorem quarter_total (T : ℕ) :
    (∑ t ∈ range T, (sqCost (output interval (fun _ => 1/4) losses 1 twiceLast t)).toReal) ≤ 4 := by
  have h := fixed_zero_loss interval (1/4) (by norm_num) 2 (by norm_num) losses 1 twiceLast one_in T
    (fun _ _ => sq_lower) (fun t _ => admissible t) (fixed_legal _ T) 0 zero_in
    (by norm_num) (fun _ _ => by simp [losses, sqCost])
  norm_num [losses] at h ⊢
  exact h

theorem after_one :
    output interval (fun _ => 1/4) losses 1 twiceLast 1 = 1/2 := by
  change BanditRL.OnlineGradientDescent.project interval
    ((1:ℝ) - ((1:ℝ)/4) • ((2:ℝ)*1)) = 1/2
  rw [show (1:ℝ) - ((1:ℝ)/4) • ((2:ℝ)*1) = 1/2 by norm_num]
  apply BanditRL.OnlineGradientDescent.project_eq_of_variational
  · norm_num [interval]
  · intro w _
    simp

theorem tuned_zero (T : ℕ) :
    regret interval (fun _ => 1/4) losses 1 twiceLast 0 T ≤ 8 := by
  have h := fixed_oracle_bound interval 2 1 (by norm_num) zero_lt_one losses 1 twiceLast one_in T
    (fun _ _ => sq_lower) (fun t _ => admissible t) 0 zero_in (fixed_legal _ T)
  norm_num [losses, sqCost, zero_cap] at h ⊢
  exact h

theorem tuned_sixteen :
    regret interval (fun _ => 1/8) losses 1 twiceLast 1 16 ≤ 8 := by
  have h := fixed_oracle_bound interval 2 1 (by norm_num) zero_lt_one losses 1 twiceLast one_in 16
    (fun _ _ => sq_lower) (fun t _ => admissible t) 1 one_in (fixed_legal _ 16)
  norm_num [losses, sqCost, above_threshold] at h ⊢
  exact h

end Tests.OnlineFixedOracleCanary
