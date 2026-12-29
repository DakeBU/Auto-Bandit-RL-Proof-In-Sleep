import BanditRLProof.RL.NaturalConsistency
import Tests.NaturalInputs
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalConsistencyCanary

open BanditRLProof.PolicyGradient Tests.NaturalInputsCanary

theorem actual_differential :
    DifferentiableAt ℝ (tableObjective remoteV) (tableVector flat) :=
  vector_return_differentiable stay _ _ (by norm_num) (by norm_num)
    lockedPay locked_pay_range flat

theorem remote_gradient_pos :
    0 < gradient (tableObjective remoteV) (tableVector flat) (true,true) := by
  unfold remoteV
  rw [vector_return_coordinate stay _ _ (by norm_num) (by norm_num) lockedPay
    locked_pay_range flat true true, high_entry, mul_one]
  exact mul_pos remote_present (softmaxProbability_pos _ _)

theorem local_gradient_zero :
    gradient (tableObjective localV) (tableVector flat) = 0 :=
  locked_zero_gradient stay stay_apply _

theorem remote_system :
    logitFisher flat remoteWeight refTable =
      gradient (tableObjective remoteV) (tableVector flat) :=
  fisher_consistency stay _ _ (by norm_num) (by norm_num) lockedPay locked_pay_range flat

theorem local_null_reference : logitFisher flat localWeight refTable = 0 :=
  (fisher_consistency stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range flat).trans local_gradient_zero

theorem nonzero_reference : refTable ≠ 0 := by
  intro h
  have e := high_entry
  rw [h] at e
  exact zero_ne_one e

theorem one_action_consistency (P : Kernel (Bool × Unit) Bool) [IsMarkovKernel P]
    (x : Bool → Unit → ℝ) :
    logitFisher x (policyVisits P (Measure.dirac false) 0 x)
      (discountedAdvantage P 0 (fun _ => 0) x) =
      gradient (tableObjective (logitReturn P (Measure.dirac false) 0 (fun _ => 0))) (tableVector x) :=
  fisher_consistency P _ _ le_rfl zero_lt_one _ (fun _ => ⟨le_rfl, zero_le_one⟩) x

end Tests.NaturalConsistencyCanary
