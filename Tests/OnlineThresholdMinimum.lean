import BanditRLProof.OnlineThresholdMinimum
import Tests.OnlineKnownPenalty
import Tests.OnlineShrinkage

namespace Tests.OnlineThresholdMinimumCanary

open Finset BanditRL.OnlineConvex BanditRL.OnlineRisk BanditRL.OnlineLearning.Leader
open Tests.OnlineKnownPenaltyCanary
open Tests.OnlineShrinkageCanary

theorem growth_active (y : ℝ) :
    absCost 2 3 5 (-1) + 2 / 2 * (y-(-1))^2 ≤ absCost 2 3 5 y :=
  abs_cost_growth (a:=2) (b:=3) (θ:=5) (x:=(-1)) (v:=(-1)) (by norm_num)
    (by rw [abs_subgradient_negative _ (by norm_num)]; simp) (by norm_num) y

theorem growth_kink (y : ℝ) :
    absCost 2 2 0 0 + 2 / 2 * (y-0)^2 ≤ absCost 2 2 0 y :=
  abs_cost_growth (a:=2) (b:=2) (θ:=0) (x:=0) (v:=0) (by norm_num)
    (by rw [abs_subgradient_zero]; norm_num [Set.mem_Icc]) (by norm_num) y

theorem estimate_equal (y : ℝ) :
    let x := softThreshold 2 3 3
    absCost 2 3 3 x + 2 / 2 * (y-x)^2 ≤ absCost 2 3 3 y :=
  threshold_growth (a:=2) (b:=3) (by norm_num) (by norm_num) 3 y

theorem estimate_right (y : ℝ) :
    let x := softThreshold 2 3 5
    absCost 2 3 5 x + 2 / 2 * (y-x)^2 ≤ absCost 2 3 5 y :=
  threshold_growth (a:=2) (b:=3) (by norm_num) (by norm_num) 5 y

theorem minimizer_zero (x : ℝ) :
    (∀ y, absCost 2 0 0 x ≤ absCost 2 0 0 y) ↔ x = softThreshold 2 0 0 :=
  threshold_characterization (a:=2) (b:=0) (by norm_num) (by norm_num) 0 x

theorem minimizer_side (x : ℝ) :
    (∀ y, absCost 2 3 (-5) x ≤ absCost 2 3 (-5) y) ↔ x = softThreshold 2 3 (-5) :=
  threshold_characterization (a:=2) (b:=3) (by norm_num) (by norm_num) (-5) x

theorem optimal_exact (x : ℝ) :
    (∀ y, absCost 2 3 (-3) x ≤ absCost 2 3 (-3) y) ↔
      ∃ v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) x,
        2 * x + 3 * v + (-3) = 0 :=
  threshold_optimality (a:=2) (b:=3) (by norm_num) (by norm_num) (-3) x

theorem optimal_positive (x : ℝ) :
    (∀ y, absCost 2 3 5 x ≤ absCost 2 3 5 y) ↔
      ∃ v ∈ SourceSubdifferential (fun y : ℝ => ((|y| : ℝ) : EReal)) x,
        2 * x + 3 * v + 5 = 0 :=
  threshold_optimality (a:=2) (b:=3) (by norm_num) (by norm_num) 5 x

end Tests.OnlineThresholdMinimumCanary
