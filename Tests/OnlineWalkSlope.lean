import BanditRLProof.OnlineWalkSlope
import Tests.OnlineSignCube
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting
noncomputable section
namespace Tests.OnlineWalkSlopeCanary

open BanditRL.OnlineLower Tests.OnlineSignCubeCanary

theorem last_deletes :
    cubeMean 3 (fun w => |walkSum w - signedOutcome (w 2)|) = walkAbs 2 :=
  walk_absolute_remove 2 2

theorem negative_sign (s : ℝ) :
    -walkSlope s = (|s+1|+|s-1|)/2 - |s+1| := by
  simpa [signedOutcome] using walk_slope_identity false s

theorem negative_integer : ((-7:ℤ):ℝ) * walkSlope (-7:ℤ) = |((-7:ℤ):ℝ)| :=
  walk_slope_lattice (-7)

theorem lattice_essential : (1/2:ℝ) * walkSlope (1/2) ≠ |(1/2:ℝ)| := by
  norm_num [walkSlope]

end Tests.OnlineWalkSlopeCanary
