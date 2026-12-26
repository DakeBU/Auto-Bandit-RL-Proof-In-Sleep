import BanditRLProof.OnlineGuessingPath
import Tests.OnlineSquareFeedback
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineGuessingPathCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineSquareFeedbackCanary

def played (t : ℕ) : ℝ :=
  output unitInterval guessSchedule (squareStream alternating) 0 observedSlope t

theorem clip_large :
    output unitInterval (fun _ => 2) (squareStream alternating) 0 observedSlope 1 = 1 := by
  change output unitInterval (fun _ => 2) (squareStream alternating) 0 observedSlope (0+1) = 1
  rw [square_clamp]
  norm_num [output_zero,alternating]

theorem measured_norm (t : ℕ) :
    ‖selected unitInterval guessSchedule (squareStream alternating) 0 observedSlope t‖ ≤ 2 :=
  square_norm alternating 0 (by norm_num) t (alternating_ok t)

theorem first_step : guessSchedule 0 = 1/2 := by norm_num [guessSchedule]

theorem second_step : guessSchedule 1 = 1/4 := by norm_num [guessSchedule]

theorem initial_play : played 0 = 0 := rfl

theorem first_outcome : played 1 = 1 := by
  unfold played
  rw [guess_is_mean alternating 0 1 (by decide) (fun t _ => alternating_ok t)]
  norm_num [empiricalMean,alternating]

theorem same_first :
    output unitInterval guessSchedule (squareStream alternating) 1 observedSlope 1 = 1 := by
  rw [guess_is_mean alternating 1 1 (by decide) (fun t _ => alternating_ok t)]
  norm_num [empiricalMean,alternating]

theorem mean_after_two : played 2 = 1/2 := by
  unfold played
  rw [guess_is_mean alternating 0 2 (by decide) (fun t _ => alternating_ok t)]
  norm_num [empiricalMean,alternating,Finset.sum_range_succ]

theorem empty_half :
    output unitInterval guessSchedule (squareStream alternating) (1/2) observedSlope 0 =
      meanPredict alternating 0 :=
  mean_path alternating 0 (fun t _ => alternating_ok t)

theorem past_only (t : ℕ) :
    output unitInterval guessSchedule (squareStream alternating) (1/2) observedSlope t =
      meanPredict alternating t :=
  mean_path alternating t (fun i _ => alternating_ok i)

end Tests.OnlineGuessingPathCanary
