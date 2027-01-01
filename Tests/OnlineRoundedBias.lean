import BanditRLProof.OnlineRoundedBias
import Tests.OnlineTargetBias
import Mathlib.Tactic

noncomputable section
namespace Tests.OnlineRoundedBiasCanary

open BanditRL.OnlineLower Tests.OnlineTargetBiasCanary

theorem first_integer : roundedBias 4 1 = 1 := by
  rw [roundedBias,first_target]
  norm_num

theorem odd_target : targetBias 9 1 = 3/2 := by
  norm_num [targetBias]

theorem odd_floor : roundedBias 9 1 = 1 := by
  rw [roundedBias,odd_target]
  exact (Nat.floor_eq_iff (by norm_num : (0:ℝ) ≤ 3/2)).2 ⟨by norm_num, by norm_num⟩

theorem full_window :
    (roundedBias 16 2:ℝ) ≤ targetBias 16 2 ∧
    targetBias 16 2 ≤ (16:ℝ) ^ (3/4:ℝ)/2 ∧
    (16:ℝ) ^ (3/4:ℝ)/2 ≤ 16/2 := by
  simpa only [Nat.cast_ofNat] using eq_5_1 16 2 (by norm_num) (by norm_num)

theorem open_rounding_error :
    0 < targetBias 9 1 - roundedBias 9 1 ∧ targetBias 9 1 - roundedBias 9 1 < 1 := by
  rw [odd_target,odd_floor]
  norm_num

theorem positive_legal :
    0 < roundedBias 16 2 ∧ 2*roundedBias 16 2 ≤ 16 :=
  ⟨(rounded_legal 16 2 (by norm_num) (by norm_num)).1,
    (rounded_legal 16 2 (by norm_num) (by norm_num)).2.1⟩

end Tests.OnlineRoundedBiasCanary
