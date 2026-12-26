import BanditRLProof.RL.StateEnvelope
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.StateEnvelopeCanary

open BanditRLProof.PolicyGradient

abbrev holdState : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)

abbrev insist (a : Bool) : Kernel Unit Bool :=
  Kernel.deterministic (fun _ => a) (measurable_of_countable _)

def singlePay (x : Unit × Bool) : ℝ := if x.2 then 1 else 0

theorem single_range (x : Unit × Bool) : singlePay x ∈ Set.Icc (0:ℝ) 1 := by
  unfold singlePay
  split <;> simp

theorem at_true : primalCost (Measure.dirac true) (fun b => if b then 7 else -2) = 7 := by
  rw [start_at_point]
  rfl

theorem value_range (a : Bool) :
    stateValue holdState (insist a) singlePay (1/2) () ∈ Set.Icc (0:ℝ) 2 := by
  have h := state_interval holdState (insist a) (1/2) (by norm_num) (by norm_num)
    singlePay single_range ()
  norm_num at h
  exact h

theorem immediate_q (a : Bool) (x : Unit × Bool) :
    actionValue holdState (insist a) singlePay 0 x = singlePay x := by
  rw [(stationary_consistency holdState (insist a) single_range le_rfl zero_lt_one).2]
  ring

theorem immediate_v (a : Bool) (s : Unit) :
    stateValue holdState (insist a) singlePay 0 s = singlePay (s,a) := by
  rw [(stationary_consistency holdState (insist a) single_range le_rfl zero_lt_one).1,
    Kernel.deterministic_apply, integral_dirac, immediate_q]

theorem abs_one (a : Bool) (x : Unit × Bool) :
    |advantage holdState singlePay 0 (insist a) x| ≤ 1 := by
  simpa using advantage_bound holdState (insist a) 0 le_rfl zero_lt_one singlePay single_range x

end Tests.StateEnvelopeCanary
