import BanditRLProof.RL.TwoMoveLogits
import Tests.SoftmaxKernel
import Tests.TwoMoveValue
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.TwoMoveLogitsCanary

open BanditRLProof.PolicyGradient Tests.SoftmaxKernelCanary Tests.TwoMoveValueCanary

theorem inactive_rows (i : Fin 5) (hi : 2 ≤ i) (z : ℝ) (a : Bool) : pairedLogits z i a = 0 := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [pairedLogits,h0,h1]

theorem signed_cells (z : ℝ) :
    pairedLogits z 0 true = 0 ∧ pairedLogits z 0 false = z ∧
    pairedLogits z 1 true = z ∧ pairedLogits z 1 false = 0 := by
  norm_num [pairedLogits]

theorem positive_branch :
    softmaxProbability (pairedLogits (Real.log 3) 1) true = 3/4 :=
  fork_row_probabilities.2.1

theorem negative_branch :
    softmaxProbability (pairedLogits (-Real.log 3) 0) false = 1/4 :=
  fork_row_probabilities.2.2.1

theorem midpoint_table :
    ((1:ℝ)/2) • pairedLogits (Real.log 3) + ((1:ℝ)/2) • pairedLogits (-Real.log 3) =
      (0 : Fin 5 → Bool → ℝ) := by
  rw [fork_midpoint]
  funext s a
  simp [pairedLogits]

theorem unit_payments :
    twoMoveMean 1 (pairedLogits (Real.log 3)) = 9/16 ∧
    twoMoveMean 1 (pairedLogits (-Real.log 3)) = 1/16 ∧
    twoMoveMean 1 (pairedLogits 0) = 1/4 := by
  simpa using fork_endpoints 1

end Tests.TwoMoveLogitsCanary
