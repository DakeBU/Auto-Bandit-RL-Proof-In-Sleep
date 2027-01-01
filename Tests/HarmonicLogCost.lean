import BanditRLProof.RL.HarmonicLogCost
import Tests.TabularBonus
import Tests.TabularCharges

namespace Tests.HarmonicLogCostCanary

open Finset BanditRLProof.RL.TabularExploration
open Tests.TabularBonusCanary
open Tests.TabularChargesCanary

local notation "UniquePair" => (fun _ _ : ℕ => (0 : Fin 1))

theorem printed_constant_fails : Real.log 2 < 1 := by
  have t := harmonic_sum_counterexample UniquePair UniquePair 1 1 (by norm_num) (by norm_num)
  norm_num [tabularPenalty,stage_visits_eq] at t
  exact t

theorem actual_log_fails :
    Real.log 4 * Real.log 2 < Real.log 4 := by
  have t := harmonic_sum_counterexample UniquePair UniquePair 1 (Real.log 4) (by norm_num)
    (Real.log_pos (by norm_num))
  norm_num [tabularPenalty,stage_visits_eq] at t
  exact t

theorem second_increment : Real.log 2 * (1/2) ≤ Real.log 3 - Real.log 2 := by
  have t := reciprocal_log_step 1
  norm_num at t
  exact t

theorem third_increment : Real.log 2 * (1/3) ≤ Real.log 4 - Real.log 3 := by
  have t := reciprocal_log_step 2
  norm_num at t
  exact t

theorem second_prefix : (3:ℝ)/2 ≤ Real.log 3 / Real.log 2 := by
  have t := sharp_prefix_bound 2
  norm_num [sum_range_succ] at t
  exact t

theorem third_prefix : (11:ℝ)/6 ≤ Real.log 4 / Real.log 2 := by
  have t := sharp_prefix_bound 3
  norm_num [sum_range_succ] at t
  exact t

theorem multiplier_exceeds_one (C : ℝ)
    (hb : ∀ n : ℕ, (∑ j ∈ range n, 1 / ((j : ℝ) + 1)) ≤ C * Real.log ((n : ℝ) + 1)) :
    1 < C := by
  apply lt_of_lt_of_le _ (sharp_prefix_necessary C hb)
  rw [lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul]
  exact printed_constant_fails

theorem no_unit_multiplier :
    ¬ (∀ n : ℕ, (∑ j ∈ range n, 1 / ((j : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1)) := by
  intro hb
  have t := sharp_prefix_necessary 1 (by simpa using hb)
  rw [div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)), one_mul] at t
  exact (not_le.mpr printed_constant_fails) t

end Tests.HarmonicLogCostCanary
