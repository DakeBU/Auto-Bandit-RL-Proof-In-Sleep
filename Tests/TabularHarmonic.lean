import BanditRLProof.RL.TabularHarmonic
import Tests.TabularBonus
import Tests.TabularCharges
import Tests.HarmonicLogCost

namespace Tests.TabularHarmonicCanary

open Finset BanditRLProof.RL.TabularExploration
open Tests.TabularBonusCanary
open Tests.TabularChargesCanary
open Tests.HarmonicLogCostCanary

local notation "FixedPath" => (fun _ _ : ℕ => (0 : Fin 1))

theorem signed_penalty (K : ℕ) :
    (∑ k ∈ range K, tabularPenalty 1 1 (-1) 2 (stageVisits FixedPath FixedPath 0 k (0,0))) =
      -2 * ∑ p, ∑ j ∈ range (stageVisits FixedPath FixedPath 0 K p), 1 / ((j:ℝ) + 1) := by
  simpa using tabular_penalty_identity FixedPath FixedPath 1 K (-1) 2

theorem unit_penalty (K : ℕ) :
    (∑ k ∈ range K, tabularPenalty 1 1 1 1 (stageVisits FixedPath FixedPath 0 k (0,0))) =
      ∑ p, ∑ j ∈ range (stageVisits FixedPath FixedPath 0 K p), 1 / ((j:ℝ) + 1) := by
  simpa using tabular_penalty_identity FixedPath FixedPath 1 K 1 1

theorem stage_harmonic_two :
    (∑ p, ∑ j ∈ range (stageVisits FixedPath FixedPath 0 2 p), 1 / ((j:ℝ) + 1)) ≤
      Real.log 3 / Real.log 2 := by
  have t := stage_reciprocal_sum FixedPath FixedPath 0 2
  norm_num at t ⊢
  exact t

theorem stage_harmonic_four (x : ℕ → ℕ → Fin 2) :
    (∑ p, ∑ j ∈ range (stageVisits x FixedPath 1 4 p), 1 / ((j:ℝ) + 1)) ≤
      2 * (Real.log 5 / Real.log 2) := by
  have t := stage_reciprocal_sum x FixedPath 1 4
  norm_num at t ⊢
  exact t

theorem repaired_singleton :
    tabularPenalty 1 1 1 1 0 ≤ 1 := by
  have t := tabular_penalty_sum FixedPath FixedPath 1 1 1 1 (by norm_num) (by norm_num)
  norm_num [stage_visits_eq, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'] at t
  exact t

theorem repaired_two_stages (K : ℕ) :
    (∑ k ∈ range K, ∑ h ∈ range 2, tabularPenalty 1 2 1 1
      (stageVisits FixedPath FixedPath h k (0,0))) ≤
      8 * (Real.log ((K:ℝ) + 1) / Real.log 2) := by
  have t := tabular_penalty_sum FixedPath FixedPath 2 K 1 1 (by norm_num) (by norm_num)
  norm_num at t ⊢
  exact t

end Tests.TabularHarmonicCanary
