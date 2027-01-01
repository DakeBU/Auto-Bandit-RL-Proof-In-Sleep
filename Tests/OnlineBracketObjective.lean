import BanditRLProof.OnlineBracketObjective
import Tests.OnlineRateRoots
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineBracketObjectiveCanary

open BanditRL.OnlineLower Tests.OnlineRateRootsCanary

theorem window_four :
    biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1 = 1 := by
  have h : Real.sqrt (Real.exp 1*(4:ℕ))*(4*Real.sqrt (Real.exp 1))*1/(8*1) = Real.exp 1 := by
    rw [Real.sqrt_mul (Real.exp_pos _).le]
    norm_num
    nlinarith [Real.sq_sqrt (Real.exp_pos 1).le]
  unfold biasLevel
  rw [h]
  have hw := (lambertW_spec (Real.exp 1).toNNReal).2 1 (by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
    simp)
  simp [← hw]

theorem reject_two (U L ε : ℝ) (h : 1 ≤ biasLevel 2 U L ε) :
    ¬ biasLevel 2 U L ε ≤ Real.sqrt 2/2 := by
  intro hu
  have g := horizon_minimum 2 _ h (by simpa using hu)
  omega

theorem permitted_comparison :
    (lambertW (Real.sqrt 4*3*1/(5*2)).toNNReal : ℝ) ≤ biasLevel 4 3 1 2 := by
  simpa only [Nat.cast_ofNat] using
    rate_lambert_le 4 3 1 2 (by norm_num) (by norm_num) (by norm_num)

theorem zero_bracket :
    lowerBracket 4 0 2 1 1 =
      4*1 * penaltyObjective (Real.sqrt 4*0*2/(4*1)) (Real.sqrt (2*1-1)) - 2*0*2 + 1 := by
  simpa only [Nat.cast_ofNat] using bracket_objective 4 1 (by norm_num) (by norm_num) 0 2 1

end Tests.OnlineBracketObjectiveCanary
