import BanditRLProof.RL.PolicyImprovement
import Tests.StateEnvelope
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.PolicyImprovementCanary

open BanditRLProof.PolicyGradient Tests.StateEnvelopeCanary

theorem gain_from_false (x : Unit × Bool) :
    advantage holdState singlePay 0 (insist false) x = singlePay x := by
  simp [advantage,immediate_v,immediate_q,singlePay]

theorem gain_from_true (x : Unit × Bool) :
    advantage holdState singlePay 0 (insist true) x ≤ 0 := by
  rw [advantage,immediate_v,immediate_q]
  exact sub_nonpos.mpr (single_range x).2

theorem better_at_start (a : Bool) (s : Unit) :
    stateValue holdState (insist false) singlePay 0 s ≤ stateValue holdState (insist a) singlePay 0 s := by
  apply state_gain holdState (insist false) 0 le_rfl zero_lt_one singlePay single_range
  intro u
  apply sum_nonneg
  intro i _
  rw [gain_from_false]
  exact mul_nonneg measureReal_nonneg (single_range _).1

theorem strict_at_start (s : Unit) :
    stateValue holdState (insist false) singlePay 0 s < stateValue holdState (insist true) singlePay 0 s := by
  simp [immediate_v,singlePay]

theorem optimal_at_least_one (s : Unit) : 1 ≤ topV holdState singlePay 0 s := by
  simpa [immediate_v,singlePay] using
    state_ceiling holdState (insist true) 0 le_rfl zero_lt_one singlePay single_range s

end Tests.PolicyImprovementCanary
