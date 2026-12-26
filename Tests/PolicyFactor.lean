import BanditRLProof.RL.PolicyFactor
import Tests.InitialOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.PolicyFactorCanary

open BanditRLProof.PolicyGradient Tests.InitialOccupationCanary

def always : Kernel Bool Bool := Kernel.const _ (Measure.dirac true)

instance always_ok : IsMarkovKernel always := by unfold always; infer_instance

theorem forbidden (s : Bool) (t : ℕ) :
    (marginal (transition restart always) (choose always ∘ₘ coin) t).real {(s,false)} = 0 := by
  rw [marginal_policy]
  simp [always, Measure.real]

theorem no_arrivals (a : Bool) :
    planMass restart (1/2) (Measure.dirac false) flip (true,a) = 0 := by
  rw [discounted_factor restart flip _ _ (by norm_num) (by norm_num)]
  rw [(average_flow restart flip (by norm_num) (by norm_num) (Measure.dirac false)).1.2]
  simp [incoming, restart, Measure.real]

theorem first_pair (s a : Bool) :
    planMass restart 0 coin flip (s,a) = 1/4 := by
  rw [discounted_factor restart flip coin _ le_rfl zero_lt_one,
    (average_flow restart flip le_rfl zero_lt_one coin).1.2]
  norm_num [Tests.InitialOccupationCanary.flip, coin_mass]

theorem rare_state :
    visits (planMass restart (1/2) coin flip) true = 1/4 := by
  rw [(average_flow restart flip (by norm_num) (by norm_num) coin).1.2]
  have h : ∀ x, (restart x).real {true} = 0 := fun x => by simp [restart, Measure.real]
  norm_num [incoming, h, coin_mass]

theorem rare_pair (a : Bool) : planMass restart (1/2) coin flip (true,a) = 1/8 := by
  rw [discounted_factor restart flip coin _ (by norm_num) (by norm_num), rare_state]
  norm_num [Tests.InitialOccupationCanary.flip, coin_mass]

end Tests.PolicyFactorCanary
