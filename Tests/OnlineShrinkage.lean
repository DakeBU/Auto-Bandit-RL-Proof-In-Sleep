import BanditRLProof.OnlineShrinkage
import Tests.OnlineKnownPenalty

namespace Tests.OnlineShrinkageCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk BanditRL.OnlineLearning.Leader
open Tests.OnlineKnownPenaltyCanary

theorem middle_equal :
    softThreshold 2 3 (-3) = 0 ∧
    (-(-3) / 3) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) 0 ∧
    2 * softThreshold 2 3 (-3) + 3 * (-(-3) / 3) + (-3) = 0 :=
  threshold_middle (θ:=(-3)) (a:=2) (b:=3) (by norm_num) (by norm_num)

theorem middle_zero :
    softThreshold 2 0 0 = 0 ∧
    (-0 / 0) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) 0 ∧
    2 * softThreshold 2 0 0 + 0 * (-0 / 0) + 0 = 0 :=
  threshold_middle (θ:=0) (a:=2) (b:=0) (by norm_num) (by norm_num)

theorem right_positive :
    softThreshold 2 3 5 = -(5 - 3) / 2 ∧
    (-1:ℝ) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold 2 3 5) ∧
    2 * softThreshold 2 3 5 + 3 * (-1) + 5 = 0 :=
  threshold_right (θ:=5) (a:=2) (b:=3) (by norm_num) (by norm_num) (by norm_num)

theorem right_unpenalized :
    softThreshold 2 0 3 = -(3 - 0) / 2 ∧
    (-1:ℝ) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold 2 0 3) ∧
    2 * softThreshold 2 0 3 + 0 * (-1) + 3 = 0 :=
  threshold_right (θ:=3) (a:=2) (b:=0) (by norm_num) (by norm_num) (by norm_num)

theorem left_negative :
    softThreshold 2 3 (-5) = -((-5) + 3) / 2 ∧
    (1:ℝ) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold 2 3 (-5)) ∧
    2 * softThreshold 2 3 (-5) + 3 * 1 + (-5) = 0 :=
  threshold_left (θ:=(-5)) (a:=2) (b:=3) (by norm_num) (by norm_num) (by norm_num)

theorem left_unpenalized :
    softThreshold 2 0 (-3) = -((-3) + 0) / 2 ∧
    (1:ℝ) ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold 2 0 (-3)) ∧
    2 * softThreshold 2 0 (-3) + 0 * 1 + (-3) = 0 :=
  threshold_left (θ:=(-3)) (a:=2) (b:=0) (by norm_num) (by norm_num) (by norm_num)

theorem stationary_boundary :
    ∃ v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold 2 3 3),
      2 * softThreshold 2 3 3 + 3 * v + 3 = 0 :=
  threshold_stationary (a:=2) (b:=3) (by norm_num) (by norm_num) 3

theorem stationary_left :
    ∃ v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) (softThreshold 2 4 (-8)),
      2 * softThreshold 2 4 (-8) + 4 * v + (-8) = 0 :=
  threshold_stationary (a:=2) (b:=4) (by norm_num) (by norm_num) (-8)

end Tests.OnlineShrinkageCanary
