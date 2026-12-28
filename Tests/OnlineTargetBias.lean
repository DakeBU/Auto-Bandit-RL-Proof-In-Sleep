import BanditRLProof.OnlineTargetBias
import Mathlib.Tactic

noncomputable section
namespace Tests.OnlineTargetBiasCanary

open BanditRL.OnlineLower

theorem no_empty_A (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt (0:ℕ)/2) : False := by
  have := horizon_minimum 0 A ha hu
  omega

theorem no_two_A (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt (2:ℕ)/2) : False := by
  have := horizon_minimum 2 A ha hu
  omega

theorem singleton_window (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt 4/2) : A = 1 := by
  norm_num at hu
  linarith

theorem zero_power : (0:ℝ) ^ (3/4:ℝ) = 0 := by
  rw [← nested_power 0 le_rfl]
  simp

theorem power_sixteen : (16:ℝ) ^ (3/4:ℝ) = 8 := by
  rw [← nested_power 16 (by norm_num)]
  norm_num

theorem first_target : targetBias 4 1 = 1 := by
  norm_num [targetBias]

end Tests.OnlineTargetBiasCanary
