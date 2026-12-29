import BanditRLProof.OnlineHorizonTilt
import Mathlib.Tactic

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineHorizonTiltCanary

open BanditRL.OnlineLower

theorem earliest : 0 < horizonTilt 2 3 :=
  horizon_tilt_pos 2 (by decide) 3 (by norm_num)

theorem degeneracy (L : ℝ) : horizonTilt 1 L = 0 := by
  simp [horizonTilt]

theorem no_scale (n : ℕ) : horizonTilt n 0 = 0 := by
  simp [horizonTilt]

theorem discount_four :
    4*((horizonTilt 4 2*2)^2/2) = Real.log 2 := by
  have hp := horizon_discount 4 (by decide) 2 (by norm_num)
  have hf : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2*2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    exact (two_mul _).symm
  norm_num [hf] at hp
  linarith

theorem charge_unit :
    Real.log (2/(2*horizonTilt 2 1)) =
      Real.log 2/2 - Real.log (Real.log 2)/2 := by
  simpa using horizon_charge 2 (by decide) 1 1 2 (by norm_num) (by norm_num) (by norm_num)

end Tests.OnlineHorizonTiltCanary
