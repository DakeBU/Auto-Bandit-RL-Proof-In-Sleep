import BanditRLProof.OnlineGuessingEstimates
import Tests.OnlineRootSchedule
import Tests.OnlineEstimateOrder
import Mathlib.Tactic

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineGuessingEstimatesCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineRootScheduleCanary Tests.OnlineEstimateOrderCanary

theorem open_left :
    SourceLipschitzOn (squareStream (fun _ => 0) 3) (Ioo (-(1/2):ℝ) (3/2)) 3 :=
  square_open_three _ _ (by norm_num)

theorem open_right :
    SourceLipschitzOn (squareStream (fun _ => 1) 0) (Ioo (-(1/2):ℝ) (3/2)) 3 :=
  square_open_three _ _ (by norm_num)

theorem first_valid :
    squaredBestRegret (fun _ => 1) (output unitInterval (rootSchedule 8)
      (squareStream (fun _ => 1)) 0 observedSlope) 1 ≤ 8 := by
  rw [← first_bound]
  exact (two_guarantees (fun _ => 1) 0 (by norm_num) 1 (by decide)
    (fun _ _ => by norm_num) 8 (by norm_num)).2

theorem first_valid_log :
    squaredBestRegret (fun _ => 1) (output unitInterval guessSchedule
      (squareStream (fun _ => 1)) 0 observedSlope) 1 ≤ 16 := by
  rw [← first_log]
  exact (two_guarantees (fun _ => 1) 0 (by norm_num) 1 (by decide)
    (fun _ _ => by norm_num) 8 (by norm_num)).1

end Tests.OnlineGuessingEstimatesCanary
