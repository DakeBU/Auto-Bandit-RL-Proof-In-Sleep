import BanditRLProof.OnlineDualDirection

open BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineConvex

namespace Tests.OnlineDualDirectionCanary

theorem equal_points (x u v : ℝ) :
    ‖x-x‖ ≤ (1/(3:ℝ)) * dualSize (fun y : ℝ => ‖y‖) (u-v) := by
  have hp : normLaw (fun y : ℝ => ‖y‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a y => norm_smul a y,norm_add_le⟩
  exact (corrected_direction hp 3 (by norm_num) x x u v 0 0 (by simp) (by simp)).2

theorem sign_witness :
    inner ℝ ((0:ℝ)-1) ((1:ℝ)-0) < 1 * ‖(1:ℝ)-0‖^2 ∧
    1 * ‖(1:ℝ)-0‖^2 ≤ inner ℝ ((1:ℝ)-0) ((1:ℝ)-0) := by
  have hp : normLaw (fun y : ℝ => ‖y‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a y => norm_smul a y,norm_add_le⟩
  have h := reversed_direction_fails.1
  exact ⟨reversed_direction_fails.2.2,
    (corrected_direction hp 1 zero_lt_one 1 0 1 0 _ _ (h 1 0) (h 0 1)).1⟩

end Tests.OnlineDualDirectionCanary
