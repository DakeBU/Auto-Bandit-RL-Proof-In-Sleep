import BanditRLProof.RL.LockedImprovement
import Tests.LockedValue
import Tests.LockedVisitation
import Tests.LockedDirection
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LockedImprovementCanary

open BanditRLProof.PolicyGradient Tests.LockedValueCanary Tests.LockedVisitationCanary Tests.LockedDirectionCanary

theorem exact_partition :
    rowPartition (flat true) (lockedAdv stay true) (Real.log 2 / (1-1/2)) = 5/4 :=
  locked_partition stay stay_apply

theorem actual_probability (L : Param →ₗ[ℝ] Param) :
    softmaxProbability (post L true) true = 1/2 :=
  (locked_policy_obstruction stay stay_apply L).1

theorem different_probability (L : Param →ₗ[ℝ] Param) :
    let c := Real.log 2 / (1-1/2)
    softmaxProbability (post L true) true ≠ softmaxProbability (flat true) true *
      Real.exp (c * lockedAdv stay true true) / rowPartition (flat true) (lockedAdv stay true) c := by
  intro c
  exact ne_of_eq_of_ne (actual_probability L)
    (ne_of_ne_of_eq (by norm_num : (1:ℝ)/2 ≠ 4/5) (locked_policy_obstruction stay stay_apply L).2.symm)

theorem no_change_in_eval (L : Param →ₗ[ℝ] Param) : remoteV (post L) - remoteV flat = 0 := by
  rw [post,locked_no_update stay stay_apply,sub_self]

theorem positive_prediction : 0 < Real.log (5/4) / (2 * Real.log 2) :=
  div_pos (Real.log_pos (by norm_num)) (mul_pos (by norm_num) step_positive)

theorem strict_failure (L : Param →ₗ[ℝ] Param) :
    let Z := fun s => rowPartition (flat s) (lockedAdv stay s) (Real.log 2 / (1-1/2))
    remoteV (post L) - remoteV flat <
      (1-1/2) / Real.log 2 * (∑ s, (Measure.dirac true).real {s} * Real.log (Z s)) :=
  locked_improvement_obstruction stay stay_apply L

theorem same_start_gap (L : Param →ₗ[ℝ] Param) : localV (post L) - localV flat = 0 := by
  rw [flat_objective,flat_objective,sub_zero]

end Tests.LockedImprovementCanary
