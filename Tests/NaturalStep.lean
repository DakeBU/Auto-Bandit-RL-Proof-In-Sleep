import BanditRLProof.RL.NaturalStep
import Tests.NaturalInputs
import Tests.NaturalConsistency
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalStepCanary

open BanditRLProof.PolicyGradient Tests.NaturalInputsCanary Tests.NaturalConsistencyCanary

abbrev chosen (s : Bool) := naturalDirection stay (Measure.dirac s) (1/2) lockedPay flat

theorem local_direction_zero : chosen false = 0 := by
  unfold chosen naturalDirection
  rw [local_gradient_zero, map_zero]

theorem remote_exact :
    logitFisher flat remoteWeight (chosen true) =
      gradient (tableObjective remoteV) (tableVector flat) :=
  natural_direction_fit stay _ _ (by norm_num) (by norm_num) lockedPay locked_pay_range flat

theorem remote_nonzero : chosen true ≠ 0 := by
  intro h
  have he := remote_exact
  rw [h, map_zero] at he
  have hp := remote_gradient_pos
  rw [← he] at hp
  exact lt_irrefl (0 : ℝ) hp

theorem reference_not_selected : refTable ≠ chosen false := by
  rw [local_direction_zero]
  exact nonzero_reference

theorem shorter_local : ‖chosen false‖ < ‖refTable‖ := by
  have fit : logitFisher flat localWeight refTable =
      gradient (tableObjective localV) (tableVector flat) :=
    local_null_reference.trans local_gradient_zero.symm
  have h := natural_direction_minimum stay (Measure.dirac false) (1/2) lockedPay flat _ fit
  exact lt_of_le_of_ne h.1 (fun he => reference_not_selected (h.2.mp he))

theorem step_unchanged (η : ℝ) :
    naturalStep stay (Measure.dirac false) (1/2) lockedPay η flat = flat :=
  locked_no_update stay stay_apply _ _ _

theorem zero_rate (s : Bool) :
    naturalStep stay (Measure.dirac s) (1/2) lockedPay 0 flat = flat := by
  funext u a
  rw [natural_step_coordinate, zero_mul, add_zero]

theorem selected_step (η : ℝ) :
    tableVector (naturalStep stay (Measure.dirac true) (1/2) lockedPay η flat) =
      tableVector flat + η • chosen true :=
  equation_10_7 stay _ _ _ _ _ _ (penrose_inverse_spec _)

end Tests.NaturalStepCanary
