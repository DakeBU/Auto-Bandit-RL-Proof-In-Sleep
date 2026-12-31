import BanditRLProof.OnlineTruncatedPenalty
import Tests.OnlineChargeBall

namespace Tests.OnlineTruncatedPenaltyCanary

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex
open Tests.OnlineChargeBallCanary

theorem binding_cap :
    sSup ((fun v : ℝ => inner ℝ (6:ℝ) v - 2 / 2 * (2 * ‖v‖) ^ 2) ''
      {v | 2 * ‖v‖ ≤ 1 / 2}) = 5 / 4 := by
  have q := (truncated_dual_penalty scaled_norm 6 2 1 (by norm_num) (by norm_num)).1
  rw [scaled_dual] at q
  norm_num [max_def] at q ⊢
  exact q

theorem nonbinding_cap :
    sSup ((fun v : ℝ => inner ℝ (6:ℝ) v - 2 / 2 * (2 * ‖v‖) ^ 2) ''
      {v | 2 * ‖v‖ ≤ 5 / 2}) = 9 / 4 := by
  have q := (truncated_dual_penalty scaled_norm 6 2 5 (by norm_num) (by norm_num)).1
  rw [scaled_dual] at q
  norm_num [max_def] at q ⊢
  exact q

theorem zero_adjustment (g v : ℝ) (hv : 2 * ‖v‖ ≤ 0)
    (D : ℝ) (hD : 1 / 2 * (2 * ‖v‖) ^ 2 ≤ D) :
    inner ℝ g v - 1 / 1 * D ≤ 0 := by
  have he := (dual_norm_law scaled_norm).2.1 0 |>.2 rfl
  have h := prediction_charge scaled_norm g 0 v 1 1 D (by norm_num) (by norm_num)
    (by simpa only [he, mul_zero] using hv) hD
  have h0 := (dual_bounds scaled_norm g).2.1
  simpa only [he, mul_zero, min_eq_right h0, zero_div] using h.1.trans h.2

end Tests.OnlineTruncatedPenaltyCanary
