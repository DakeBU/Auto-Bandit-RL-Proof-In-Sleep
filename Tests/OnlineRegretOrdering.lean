import BanditRLProof.OnlineRegretOrdering
import Tests.OnlineRootSchedule
import Tests.OnlineEstimateOrder
import Tests.OnlineGuessingEstimates
import Mathlib.Tactic

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineRegretOrderingCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineRootScheduleCanary Tests.OnlineEstimateOrderCanary Tests.OnlineGuessingEstimatesCanary

theorem pair_start : switchPair 0 = 1 := by simp [switchPair]

theorem pair_end : switchPair 1 = 0 := by simp [switchPair]

theorem pair_mean : empiricalMean switchPair 2 = 1/2 := by
  norm_num [empiricalMean,Finset.sum_range_succ,switchPair]

theorem pair_difference :
    squaredBestRegret switchPair (output unitInterval guessSchedule
      (squareStream switchPair) 0 observedSlope) 2 -
    squaredBestRegret switchPair (output unitInterval (rootSchedule 3)
      (squareStream switchPair) 0 observedSlope) 2 = 5/9 := by
  rw [pair_log,pair_root]
  norm_num

theorem first_step_third :
    output unitInterval (rootSchedule 3) (squareStream switchPair) 0 observedSlope 1 = 2/3 := by
  change output unitInterval (rootSchedule 3) (squareStream switchPair) 0 observedSlope (0+1) = _
  rw [square_clamp]
  norm_num [output_zero,switchPair,root_first]

theorem first_step_quarter :
    output unitInterval (rootSchedule 4) (squareStream switchPair) 0 observedSlope 1 = 1/2 := by
  change output unitInterval (rootSchedule 4) (squareStream switchPair) 0 observedSlope (0+1) = _
  rw [square_clamp]
  norm_num [output_zero,switchPair,rootSchedule]

theorem rejected_value :
    squaredBestRegret switchPair (output unitInterval (rootSchedule 3)
      (squareStream switchPair) 0 observedSlope) 2 ≠ 3/4 := by
  rw [pair_root]
  norm_num

theorem reversal :
    ¬ squaredBestRegret switchPair (output unitInterval guessSchedule
      (squareStream switchPair) 0 observedSlope) 2 ≤
      squaredBestRegret switchPair (output unitInterval (rootSchedule 3)
        (squareStream switchPair) 0 observedSlope) 2 :=
  not_le_of_gt remark_4_10.2.1

end Tests.OnlineRegretOrderingCanary
