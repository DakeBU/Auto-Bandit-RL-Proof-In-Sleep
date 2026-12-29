import BanditRLProof.RL.MismatchProbability
import Tests.BarrierOptimality
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.MismatchProbabilityCanary

open BanditRLProof.PolicyGradient

open Tests.StateMismatchCanary Tests.BarrierCoverageCanary Tests.BarrierOptimalityCanary

theorem same_point : 1 ≤ stateMismatch point point := by
  have hn (s : Bool) : 0 ≤ point s := by cases s <;> norm_num [point]
  have hu : ∑ s, point s = 1 := by simp [point]
  exact mismatch_unit point point hn hn hu hu (fun _ h => h)

theorem strict_two : 1 < stateMismatch half point := by
  rw [two_state_exact]
  norm_num

def other (b : Bool) : ℝ := point (!b)

theorem missing_coverage :
    (∑ s, other s) = 1 ∧ stateMismatch point other = 0 := by
  constructor
  · norm_num [other, point, Fintype.sum_bool]
  have e : (fun u => |other u / point u|) = fun _ => (0:ℝ) := by
    funext b
    cases b <;> simp [point,other]
  simp [stateMismatch,e]

theorem unit_visits (σ : Kernel Unit Bool) [IsMarkovKernel σ] :
    1 ≤ stateMismatch (fun s => law.real {s}) (visits (planMass loopZero 0 law σ)) :=
  occupancy_mismatch_unit loopZero law 0 le_rfl zero_lt_one law σ
    (fun u e => False.elim ((training_full u).ne' e))

end Tests.MismatchProbabilityCanary
