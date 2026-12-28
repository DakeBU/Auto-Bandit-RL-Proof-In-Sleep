import BanditRLProof.OnlineRateRoots
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineRateRootsCanary

open BanditRL.OnlineLower

theorem root_lower : (64:ℝ)/25 ≤ Real.exp 1 := by
  linarith [Real.exp_one_gt_d9]

theorem unit_root : Real.sqrt (2*(1:ℝ)-1) = 1 := by norm_num

theorem first_shift :
    Real.sqrt 2 ≤ 1 + (1:ℝ)/2 := by
  have h := shifted_root 1 le_rfl
  rw [unit_root,mul_one] at h
  exact h

theorem half_discount :
    Real.sqrt (2*(1:ℝ)-1)/(2*1) = 1/2 := by norm_num

theorem root_gap_four :
    Real.sqrt (2*(4:ℝ))-1 ≤ Real.sqrt (2*4-1) * (1 - 1/(2*4)) :=
  root_net 4 (by norm_num)

end Tests.OnlineRateRootsCanary
