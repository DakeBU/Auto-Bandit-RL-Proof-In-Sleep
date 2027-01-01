import BanditRLProof.OnlineEstimateOrder
import Tests.OnlineRootSchedule
import Mathlib.Tactic

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineEstimateOrderCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineRootScheduleCanary

theorem eventually_smaller :
    ∀ᶠ T : ℕ in atTop, logEstimate 2 8 T < rootEstimate 1 8 T :=
  large_prefix _ _ _ (by norm_num) (by norm_num) (by norm_num)

theorem first_bound : rootEstimate 1 8 1 = 8 := by
  norm_num [rootEstimate,rootSchedule]

theorem first_log : logEstimate 2 8 1 = 16 := by
  norm_num [logEstimate]

theorem first_order : ¬ logEstimate 2 8 1 ≤ rootEstimate 1 8 1 :=
  not_le_of_gt early_reversal

theorem second_order : ¬ rootEstimate 1 3 2 ≤ logEstimate 2 3 2 :=
  not_le_of_gt pair_order

end Tests.OnlineEstimateOrderCanary
