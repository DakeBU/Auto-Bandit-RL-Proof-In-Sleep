import BanditRLProof.RL.LimitComparison
import Tests.StateEnvelope
import Tests.PolicyImprovement
import Tests.AdvantageLimit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.LimitComparisonCanary

open BanditRLProof.PolicyGradient Tests.StateEnvelopeCanary Tests.PolicyImprovementCanary Tests.AdvantageLimitCanary

theorem comparator_one :
    ∑ x, planMass holdState 0 (Measure.dirac ()) (insist true) x * singlePay x = 1 := by
  have h := limiting_difference holdState (fixedChoice false) 0 le_rfl zero_lt_one singlePay
    single_range (fun s => singlePay (s,false)) (constant_value false)
    (fun x => singlePay x - singlePay (x.1,false)) (constant_gain false) (insist true) ()
  simpa [immediate_v,singlePay] using h.symm

theorem true_attains :
    stateValue holdState (insist true) singlePay 0 = topV holdState singlePay 0 :=
  limiting_optimality holdState (fixedChoice true) 0 le_rfl zero_lt_one singlePay single_range
    _ (fun _ => tendsto_const_nhds) (advantage holdState singlePay 0 (insist true))
    (fun _ => tendsto_const_nhds) gain_from_true

theorem unrestricted_one (s : Unit) : topV holdState singlePay 0 s = 1 := by
  rw [← true_attains, immediate_v]
  rfl

theorem false_fails (s : Unit) :
    stateValue holdState (insist false) singlePay 0 s ≠ topV holdState singlePay 0 s := by
  rw [← true_attains]
  exact (strict_at_start s).ne

end Tests.LimitComparisonCanary
