import BanditRLProof.OnlineGuessingLogarithm
import Tests.OnlineSquareFeedback
import Tests.OnlineGuessingPath
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineGuessingLogarithmCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineSquareFeedbackCanary Tests.OnlineGuessingPathCanary

theorem initial_charge :
    regret unitInterval guessSchedule (squareStream alternating) 0 observedSlope 0 1 ≤ 1 := by
  simpa using guess_comparator alternating 0 (by norm_num) 1 (by decide)
    (fun i _ => alternating_ok i) 0 (by norm_num)

theorem pair_regret : squaredBestRegret alternating played 2 = 3/2 := by
  rw [squaredBestRegret_eq_comparatorRegret alternating played 2 (fun i _ => alternating_ok i)]
  norm_num [comparatorRegret,empiricalMean,Finset.sum_range_succ,initial_play,first_outcome,alternating]

theorem interval_regret (T : ℕ) (ht : 0 < T) :
    squaredBestRegret alternating played T ≤ 1 + Real.log T :=
  example_4_11 alternating 0 (by norm_num) T ht (fun i _ => alternating_ok i)

theorem half_pair : squaredBestRegret alternating (meanPredict alternating) 2 = 3/4 := by
  rw [squaredBestRegret_eq_comparatorRegret alternating _ 2 (fun i _ => alternating_ok i)]
  norm_num [comparatorRegret,meanPredict,empiricalMean,Finset.sum_range_succ,alternating]

theorem zero_regret : squaredBestRegret (fun _ => 0) (meanPredict (fun _ => 0)) 1 = 1/4 := by
  rw [squaredBestRegret_eq_comparatorRegret _ _ 1 (by norm_num)]
  norm_num [comparatorRegret,meanPredict,empiricalMean]

theorem chapter_one_result (T : ℕ) (ht : 0 < T) :
    squaredBestRegret alternating (meanPredict alternating) T ≤ 1 + Real.log T :=
  mean_regret_log alternating T ht (fun i _ => alternating_ok i)

end Tests.OnlineGuessingLogarithmCanary
