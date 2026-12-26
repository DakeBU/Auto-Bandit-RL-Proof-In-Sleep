import BanditRLProof.RL.PolicyDerivative
import Tests.PolicyIncrement
import Tests.OccupationContinuity
import Tests.VanishingIncrement
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.PolicyDerivativeCanary

open BanditRLProof.PolicyGradient Tests.PolicyIncrementCanary Tests.OccupationContinuityCanary Tests.VanishingIncrementCanary

def current (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

theorem current_range (x : Bool × Bool) : current x ∈ Set.Icc 0 1 := by
  unfold current
  split <;> simp

theorem first_value (x : Bool × Bool) :
    actionValue track (wave 0) current 0 x = current x := by
  rw [(stationary_consistency track (wave 0) current_range le_rfl zero_lt_one).2]
  ring

theorem first_state (s : Bool) :
    visits (planMass track 0 (binary 0) (wave 0)) s = 1/2 := by
  rw [(average_flow track (wave 0) le_rfl zero_lt_one (binary 0)).1.2]
  have h : (binary 0).real {s} = 1/2 := by
    change (wave 0 true).real {s} = _
    rw [wave_entry]
    cases s <;> norm_num [p]
  simp [h]

theorem moving_start :
    HasDerivAt (fun z => expected (transition track (wave z))
      (choose (wave z) ∘ₘ binary 0) current 0) (1/2) 0 := by
  have h := (trajectory_derivative track (binary 0) 0 le_rfl zero_lt_one current current_range
    wave 0 move wave_motion).hasDerivAt
  convert h using 1
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, first_value, first_state, current, move,
    Tests.VanishingIncrementCanary.slope, ContinuousLinearMap.smul_apply]

theorem delay_matters :
    HasDerivAt (fun z => primalCost (Measure.dirac false)
      (stateValue track (wave z) previous 0)) 0 0 := by
  have h := (policy_derivative track (Measure.dirac false) 0 le_rfl zero_lt_one previous
    previous_range wave 0 move wave_motion).hasDerivAt
  have e (x) : actionValue track (wave 0) previous 0 x = previous x := by
    rw [(stationary_consistency track (wave 0) previous_range le_rfl zero_lt_one).2]
    ring
  convert h using 1
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, e, previous, move, Tests.VanishingIncrementCanary.slope,
    ContinuousLinearMap.smul_apply]

def resetState : Kernel (Bool × Bool) Bool := Kernel.const _ (Measure.dirac false)

instance reset_markov : IsMarkovKernel resetState := by unfold resetState; infer_instance

theorem discounted_sensitivity (μ : Measure Bool) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    HasDerivAt (fun z => expected (transition resetState (wave z))
      (choose (wave z) ∘ₘ μ) current γ) ((1-γ)⁻¹ * (1/2)) 0 := by
  let d := visits (planMass resetState γ μ (wave 0))
  have total : ∑ s, d s = 1 := by
    rw [show (∑ s, d s) = ∑ x, planMass resetState γ μ (wave 0) x from
      (Fintype.sum_prod_type _).symm]
    exact (average_flow resetState (wave 0) hγ hlt μ).2.1
  let Q := actionValue resetState (wave 0) current γ
  have gap (s) : Q (s,true) - Q (s,false) = 1 := by
    unfold Q
    rw [(stationary_consistency resetState (wave 0) current_range hγ hlt).2,
      (stationary_consistency resetState (wave 0) current_range hγ hlt).2]
    simp [current, resetState]
  have value : (∑ x : Bool × Bool, (d x.1 * Q x) * Tests.VanishingIncrementCanary.slope x) = 1/2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ = ∑ s, d s * (1/2) := by
        apply sum_congr rfl
        intro s _
        rw [Fintype.sum_bool]
        norm_num [Tests.VanishingIncrementCanary.slope]
        linear_combination d s / 2 * gap s
      _ = 1/2 := by rw [← sum_mul, total, one_mul]
  have h := (trajectory_derivative resetState μ γ hγ hlt current current_range
    wave 0 move wave_motion).hasDerivAt
  convert h using 1
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, ContinuousLinearMap.sum_apply,
    move, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_apply, one_mul]
  rw [value]

end Tests.PolicyDerivativeCanary
