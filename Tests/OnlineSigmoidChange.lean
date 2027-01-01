import BanditRLProof.OnlineSigmoidChange
import Mathlib.Tactic

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace Tests.OnlineSigmoidChangeCanary

open BanditRL.OnlineTraining

theorem sigmoid_middle : Real.sigmoid 0 = 1 / 2 := by
  norm_num

theorem first_tangent : deriv Real.sigmoid 0 = 1/4 :=
  (sigmoid_slope_peak 0).mpr rfl

theorem cost_away : deriv Real.sigmoid 1 < 1/4 := by
  have h := sigmoid_quarter 1
  rw [Real.norm_eq_abs] at h
  exact lt_of_le_of_ne ((le_abs_self _).trans h)
    (fun he => one_ne_zero ((sigmoid_slope_peak 1).mp he))

theorem reflected_nonpeak : deriv Real.sigmoid (-1) ≠ 1/4 := by
  rw [Ne, sigmoid_slope_peak]
  norm_num

theorem symmetric_span :
    |Real.sigmoid 2 - Real.sigmoid (-2)| ≤ 1 := by
  convert sigmoid_change 2 (-2) using 1
  norm_num

theorem one_step :
    |Real.sigmoid 1 - 1/2| ≤ 1/4 := by
  simpa [one_div] using sigmoid_change 1 0

theorem actual_deriv : HasDerivAt Real.sigmoid (1/4) 0 := by
  rw [← first_tangent]
  exact (Real.hasDerivAt_sigmoid 0).differentiableAt.hasDerivAt

end Tests.OnlineSigmoidChangeCanary
