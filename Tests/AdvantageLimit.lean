import BanditRLProof.RL.AdvantageLimit
import Tests.StateEnvelope
import Tests.PolicyImprovement
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.AdvantageLimitCanary

open BanditRLProof.PolicyGradient Tests.StateEnvelopeCanary Tests.PolicyImprovementCanary

abbrev fixedChoice (a : Bool) := fun _ : ℕ => insist a

theorem constant_limit (a : Bool) :
    ∃ v : Unit → ℝ, ∀ s, Tendsto (fun t => stateValue holdState (fixedChoice a t) singlePay 0 s)
      atTop (𝓝 (v s)) :=
  state_limit holdState (fixedChoice a) 0 le_rfl zero_lt_one singlePay single_range
    (fun _ _ _ _ => le_rfl)

theorem constant_value (a : Bool) (s : Unit) :
    Tendsto (fun t => stateValue holdState (fixedChoice a t) singlePay 0 s)
      atTop (𝓝 (singlePay (s,a))) := by
  simp only [fixedChoice, immediate_v]
  exact tendsto_const_nhds

theorem constant_gain (a : Bool) (x : Unit × Bool) :
    Tendsto (fun t => advantage holdState singlePay 0 (fixedChoice a t) x)
      atTop (𝓝 (singlePay x - singlePay (x.1,a))) := by
  simpa only [zero_mul, add_zero] using
    advantage_limit holdState (fixedChoice a) 0 le_rfl zero_lt_one singlePay single_range
      (fun s => singlePay (s,a)) (constant_value a) x

theorem positive_limit :
    Tendsto (fun t => advantage holdState singlePay 0 (fixedChoice false t) ((),true))
      atTop (𝓝 1) := by
  simpa [singlePay] using constant_gain false ((),true)

end Tests.AdvantageLimitCanary
