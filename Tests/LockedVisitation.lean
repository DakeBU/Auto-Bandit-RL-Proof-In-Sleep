import BanditRLProof.RL.LockedVisitation
import Tests.LockedValue
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LockedVisitationCanary

open BanditRLProof.PolicyGradient Tests.LockedValueCanary

theorem advantage_high : lockedAdv stay true true = 1/2 :=
  (locked_advantage stay stay_apply true).trans rfl

theorem advantage_low : lockedAdv stay true false = -(1/2) :=
  (locked_advantage stay stay_apply false).trans rfl

theorem centered_row :
    (∑ a, softmaxProbability (flat true) a * lockedAdv stay true a) = 0 := by
  rw [Fintype.sum_bool,advantage_high,advantage_low]
  norm_num [flat,softmaxProbability,softmaxDenominator]

theorem unvisited :
    letI := softmax_table_markov flat
    visits (planMass stay (1/2) (Measure.dirac false) (softmaxTable flat)) true = 0 :=
  locked_missing_state stay stay_apply

theorem full_actions (s a : Bool) : 0 < softmaxProbability (flat s) a := softmaxProbability_pos _ _

end Tests.LockedVisitationCanary
