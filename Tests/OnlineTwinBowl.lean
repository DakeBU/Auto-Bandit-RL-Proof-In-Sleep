import BanditRLProof.OnlineTwinBowl
import Tests.OnlineSupportCut
import Tests.OnlineRidgeLoss

namespace Tests.OnlineTwinBowlCanary

open Finset BanditRL.OnlineConvex
open Tests.OnlineSupportCutCanary
open Tests.OnlineRidgeLossCanary

theorem bowl_midpoint :
    twinBowl ((1/2:ℝ) • !₂[1,1] + (1/2:ℝ) • !₂[1,-1]) ≤
      (1/2:ℝ) * twinBowl !₂[1,1] + (1/2:ℝ) * twinBowl !₂[1,-1] :=
  bowl_convex.2 (Set.mem_univ _) (Set.mem_univ _) (by norm_num) (by norm_num) (by norm_num)

theorem bowl_tie : twinBowl !₂[1,0] = 2 := by norm_num [twinBowl]

theorem bowl_smaller : twinBowl 0 = 1 := by norm_num [twinBowl]

theorem bowl_zero_cut :
    (twinBowl !₂[1,0] : EReal) + (inner ℝ !₂[(2:ℝ),2] (0 - !₂[1,0]) : EReal) ≤
      (twinBowl 0 : EReal) :=
  bowl_support 0

theorem bowl_step_zero : twinBowl (!₂[1,0] - (0:ℝ) • !₂[2,2]) = 2 := by
  rw [bowl_ray 0 (by norm_num)]
  norm_num

theorem bowl_step_half : twinBowl (!₂[1,0] - (1/2:ℝ) • !₂[2,2]) = 4 := by
  rw [bowl_ray (1/2) (by norm_num)]
  norm_num

theorem bowl_step_one : twinBowl (!₂[1,0] - (1:ℝ) • !₂[2,2]) = 10 := by
  rw [bowl_ray 1 (by norm_num)]
  norm_num

theorem bowl_tiny :
    twinBowl !₂[1,0] < twinBowl (!₂[1,0] - (1/1024:ℝ) • !₂[2,2]) :=
  figure_6_2.2.2.2 _ (by norm_num)

end Tests.OnlineTwinBowlCanary
