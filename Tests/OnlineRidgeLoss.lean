import BanditRLProof.OnlineRidgeLoss
import Tests.OnlineSupportCut

namespace Tests.OnlineRidgeLossCanary

open Finset BanditRL.OnlineConvex
open Tests.OnlineSupportCutCanary

theorem ridge_midpoint :
    ridgeLoss ((1/2:ℝ) • !₂[1,1] + (1/2:ℝ) • !₂[1,-1]) ≤
      (1/2:ℝ) * ridgeLoss !₂[1,1] + (1/2:ℝ) * ridgeLoss !₂[1,-1] :=
  ridge_convex.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)

theorem ridge_tie : ridgeLoss !₂[1,0] = 1 := by norm_num [ridgeLoss]

theorem ridge_other_side : ridgeLoss !₂[-1,0] = 1 := by norm_num [ridgeLoss]

theorem ridge_zero_cut :
    (ridgeLoss !₂[1,0] : EReal) + (inner ℝ !₂[(1:ℝ),1] (0 - !₂[1,0]) : EReal) ≤
      (ridgeLoss 0 : EReal) :=
  ridge_support 0

theorem ridge_step_one : ridgeLoss (!₂[1,0] - (1:ℝ) • !₂[1,1]) = 1 := by
  rw [ridge_ray 1 (by norm_num)]
  norm_num

theorem ridge_step_two : ridgeLoss (!₂[1,0] - (2:ℝ) • !₂[1,1]) = 1 := by
  rw [ridge_ray 2 (by norm_num)]
  norm_num

theorem ridge_step_three : ridgeLoss (!₂[1,0] - (3:ℝ) • !₂[1,1]) = 2 := by
  rw [ridge_ray 3 (by norm_num)]
  norm_num

theorem ridge_signed_step :
    ridgeLoss !₂[1,0] ≤ ridgeLoss (!₂[1,0] - (-1:ℝ) • !₂[1,1]) :=
  example_6_1.2.2.2 (-1)

end Tests.OnlineRidgeLossCanary
