import BanditRLProof.OnlineFairWalk
import Tests.OnlineSignCube
import Tests.OnlineWalkSlope
import Tests.OnlineWalkRecurrence
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineFairWalkCanary

open BanditRL.OnlineLower Tests.OnlineSignCubeCanary Tests.OnlineWalkSlopeCanary Tests.OnlineWalkRecurrenceCanary

theorem tied_step : walkAbs 3 = walkAbs 4 := mean_3.trans mean_4.symm

theorem sharp_square : (walkAbs 2)^2 = 2/2 := by
  norm_num [mean_2]

theorem sharp_root : Real.sqrt ((2:ℝ)/2) = walkAbs 2 := by
  norm_num [mean_2]

theorem product_tight : ((2:ℝ)+1)/2 = walkAbs 2 * walkAbs 3 := by
  norm_num [mean_2,mean_3]

theorem product_empty_fails : ¬ (1:ℝ)/2 ≤ walkAbs 0 * walkAbs 1 := by
  norm_num [no_signs]

theorem root_empty : Real.sqrt ((0:ℝ)/2) ≤ walkAbs 0 := by
  simpa [walkAbs,walkSum] using walk_equal_weight_lower 0

theorem root_fifty : Real.sqrt (50/2:ℝ) ≤ walkAbs 50 := by
  exact_mod_cast walk_equal_weight_lower 50

theorem path_can_cancel : walkSum ![true,false] = 0 := by
  norm_num [walkSum,signedOutcome,Fin.sum_univ_succ]

end Tests.OnlineFairWalkCanary
