import BanditRLProof.RL.PayingDiscount
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.PayingDiscountCanary

open BanditRLProof.PolicyGradient

abbrev loopKernel : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)
abbrev atState : Measure Unit := Measure.dirac ()
abbrev choosePaying : Kernel Unit Bool :=
  Kernel.deterministic (fun _ => true) (measurable_of_countable _)
abbrev chooseOther : Kernel Unit Bool :=
  Kernel.deterministic (fun _ => false) (measurable_of_countable _)

theorem full_mass (s : Unit) : 0 < atState.real {s} := by
  cases s
  rw [atState,measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton ()),ENNReal.toReal_one]
  exact zero_lt_one

theorem exact_half_rate (π : Kernel Unit Bool) [IsMarkovKernel π] :
    stateValue loopKernel π payingReward (1/2) () = 2 * (π ()).real {true} := by
  rw [paying_value_discount _ _ _ (by norm_num) (by norm_num)]
  ring

theorem pure_value :
    stateValue loopKernel choosePaying payingReward (1/1000) () = 1000/999 := by
  rw [paying_value_discount _ _ _ (by norm_num) (by norm_num)]
  norm_num [choosePaying,measureReal_def,Kernel.deterministic_apply]

theorem unpaid_value :
    stateValue loopKernel chooseOther payingReward (1/1000) () = 0 := by
  rw [paying_value_discount _ _ _ (by norm_num) (by norm_num)]
  norm_num [chooseOther,measureReal_def,Kernel.deterministic_apply]

theorem mismatch_other :
    stateMismatch (fun u => atState.real {u})
      (visits (planMass loopKernel (1/1000) atState chooseOther)) = 1 :=
  singleton_state_mismatch _ _ _ (by norm_num) (by norm_num)

theorem initial_return :
    logitReturn loopKernel atState (1/1000) payingReward 0 = 500/999 := by
  rw [paying_return_discount _ _ (by norm_num) (by norm_num)]
  norm_num [softmaxProbability,softmaxDenominator]

end Tests.PayingDiscountCanary
