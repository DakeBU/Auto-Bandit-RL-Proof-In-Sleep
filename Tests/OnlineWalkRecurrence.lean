import BanditRLProof.OnlineWalkRecurrence
import Tests.OnlineSignCube
import Tests.OnlineWalkSlope
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineWalkRecurrenceCanary

open BanditRL.OnlineLower Tests.OnlineSignCubeCanary Tests.OnlineWalkSlopeCanary

theorem no_signs : walkAbs 0 = 0 := walk_absolute_initial.1

theorem one_sign : walkAbs 1 = 1 := walk_absolute_initial.2

theorem mean_2 : walkAbs 2 = 1 := by
  have he := walk_absolute_recurrence 0
  norm_num at he
  linarith only [he,no_signs,one_sign]

theorem mean_3 : walkAbs 3 = 3/2 := by
  have he := walk_absolute_recurrence 1
  norm_num at he
  linarith only [he,one_sign,mean_2]

theorem mean_4 : walkAbs 4 = 3/2 := by
  have he := walk_absolute_recurrence 2
  norm_num at he
  linarith only [he,mean_2,mean_3]

theorem mean_5 : walkAbs 5 = 15/8 := by
  have he := walk_absolute_recurrence 3
  norm_num at he
  linarith only [he,mean_3,mean_4]

theorem mean_6 : walkAbs 6 = 15/8 := by
  have he := walk_absolute_recurrence 4
  norm_num at he
  linarith only [he,mean_4,mean_5]

theorem mean_7 : walkAbs 7 = 35/16 := by
  have he := walk_absolute_recurrence 5
  norm_num at he
  linarith only [he,mean_5,mean_6]

theorem mean_8 : walkAbs 8 = 35/16 := by
  have he := walk_absolute_recurrence 6
  norm_num at he
  linarith only [he,mean_6,mean_7]

end Tests.OnlineWalkRecurrenceCanary
