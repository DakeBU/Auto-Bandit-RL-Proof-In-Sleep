import BanditRLProof.OnlineRateComparison
import Tests.OnlineRateRoots
import Tests.OnlineBracketObjective
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineRateComparisonCanary

open BanditRL.OnlineLower Tests.OnlineRateRootsCanary Tests.OnlineBracketObjectiveCanary

theorem closed_hyp :
    1 ≤ biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1 ∧ biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1 ≤ Real.sqrt 4/2 := by
  rw [window_four]
  norm_num

theorem four_value :
    lowerBracket 4 (4*Real.sqrt (Real.exp 1)) 1 1 (biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1) =
      (4*Real.sqrt (Real.exp 1))*1*Real.sqrt 4 * Real.sqrt (2*biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1-1) *
        (1 - 1/(2*biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1)) - 2*(4*Real.sqrt (Real.exp 1))*1 + 1 := by
  simpa only [Nat.cast_ofNat] using
    bracket_optimum 4 (4*Real.sqrt (Real.exp 1)) 1 1 (by positivity) (by norm_num) (by norm_num)
      closed_hyp.1 (by simpa using closed_hyp.2)

theorem four_order :
    unconstrainedRate 4 (4*Real.sqrt (Real.exp 1)) 1 1 ≤ lowerBracket 4 (4*Real.sqrt (Real.exp 1)) 1 1 (biasLevel 4 (4*Real.sqrt (Real.exp 1)) 1 1) :=
  unconstrained_rate_le 4 (4*Real.sqrt (Real.exp 1)) 1 1 (by positivity) (by norm_num) (by norm_num)
    closed_hyp.1 (by simpa using closed_hyp.2)

end Tests.OnlineRateComparisonCanary
