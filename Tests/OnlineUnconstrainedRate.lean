import BanditRLProof.OnlineUnconstrainedRate
import Tests.OnlineRateRoots
import Tests.OnlineBracketObjective
import Tests.OnlineRateComparison
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineUnconstrainedRateCanary

open BanditRL.OnlineLower Tests.OnlineRateRootsCanary Tests.OnlineBracketObjectiveCanary Tests.OnlineRateComparisonCanary

theorem constant_origin :
    ∀ g : ℕ → ℝ, (∀ i < 4, ‖g i‖ ≤ 1) → linearCost (fun _ _ => (0:ℝ)) g 0 4 ≤ 1 := by
  simp [real_regret_sum,linearRun]

theorem four_exact :
    ∃ g : ℕ → ℝ, (∀ t < 4, |g t| = 1) ∧ ∃ u : ℝ, |u| = (4*Real.sqrt (Real.exp 1)) ∧
      unconstrainedRate 4 (4*Real.sqrt (Real.exp 1)) 1 1 ≤ ∑ t ∈ range 4, g t * (linearRun (fun _ _ => (0:ℝ)) g t - u) :=
  finite_rate_witness _ 4 (4*Real.sqrt (Real.exp 1)) 1 1 (by positivity) (by norm_num) (by norm_num)
    closed_hyp.1 (by simpa using closed_hyp.2) (by decide) constant_origin

theorem four_source :
    ∃ g : ℕ → ℝ, (∀ t < 4, |g t| ≤ 1) ∧ ∃ u : ℝ, |u| = (4*Real.sqrt (Real.exp 1)) ∧
      unconstrainedRate 4 (4*Real.sqrt (Real.exp 1)) 1 1 ≤ ∑ t ∈ range 4, g t * (linearRun (fun _ _ => (0:ℝ)) g t - u) :=
  theorem_5_8_finite _ 4 (by decide) (4*Real.sqrt (Real.exp 1)) 1 1
    (by positivity) (by norm_num) (by norm_num) closed_hyp.1
    (by simpa only [biasLevel,Nat.cast_ofNat] using closed_hyp.2) constant_origin

end Tests.OnlineUnconstrainedRateCanary
