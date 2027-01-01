import BanditRLProof.RL.PayingRow
import Tests.TableGradient
import Tests.GradientTrajectory
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.PayingRowCanary

open BanditRLProof.PolicyGradient Tests.TableGradientCanary Tests.GradientTrajectoryCanary

abbrev loop : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)

abbrev chooseOne (b : Bool) : Kernel Unit Bool :=
  Kernel.deterministic (fun _ => b) (measurable_of_countable _)

theorem true_return : stateValue loop (chooseOne true) payingReward (1/2) () = 2 := by
  rw [paying_row_value]
  simp [chooseOne,Kernel.deterministic_apply,measureReal_def]

theorem false_return : stateValue loop (chooseOne false) payingReward (1/2) () = 0 := by
  rw [paying_row_value]
  simp [chooseOne,Kernel.deterministic_apply,measureReal_def]

theorem only_start : 0 < (Measure.dirac ()).real {()} := by
  rw [show ({()} : Set Unit) = Set.univ by ext x; cases x; simp,probReal_univ]
  exact zero_lt_one

theorem mixing_gap : stateValue loop (chooseOne false) payingReward (1/2) () <
    stateValue loop (chooseOne true) payingReward (1/2) () := by
  rw [true_return,false_return]
  norm_num

end Tests.PayingRowCanary
