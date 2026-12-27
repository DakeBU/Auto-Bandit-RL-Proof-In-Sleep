import BanditRLProof.RL.ComparatorVisits
import Tests.VisitedSuccessor
import Tests.ClosedVisitFlow
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.ComparatorVisitsCanary

open BanditRLProof.PolicyGradient Tests.VisitedSuccessorCanary Tests.ClosedVisitFlowCanary

abbrev fixedAction : Kernel Bool Bool :=
  Kernel.deterministic (fun _ => false) (measurable_of_countable _)

theorem changed_start_supported (d : Bool × Bool → ℝ)
    (hd : inPoly swapState (1/2) (Measure.dirac true) d) (s : Bool) (h : 0 < visits d s) :
    0 < policyVisits swapState startFalse (1/2) scoreRow s := by
  apply softmax_flow_support swapState startFalse _ (by norm_num) (by norm_num) scoreRow
    (Measure.dirac true) _ _ hd s h
  intro y _
  cases y
  · exact first_visit _
  · exact reached_after_initialization _

theorem no_mass_on_missed (θ : Bool → Bool → ℝ) :
    ¬ 0 < policyVisits stayState startFalse (1/2) θ true := by
  letI := softmax_table_markov θ
  exact no_self_reach _ (average_flow stayState (softmaxTable θ) (by norm_num)
    (by norm_num) startFalse).1

theorem deterministic_comparator (s : Bool)
    (hs : 0 < visits (planMass swapState (1/2) startFalse fixedAction) s) :
    0 < policyVisits swapState startFalse (1/2) scoreRow s :=
  comparator_visits_supported _ _ _ (by norm_num) (by norm_num) _ fixedAction _ hs

theorem deterministic_zero (s : Bool)
    (hs : 0 < visits (planMass swapState 0 startFalse fixedAction) s) :
    0 < policyVisits swapState startFalse 0 scoreRow s :=
  comparator_visits_supported _ _ _ le_rfl zero_lt_one _ fixedAction _ hs

theorem unequal_logits (s : Bool) :
    0 < policyVisits swapState startFalse (1/2) scoreRow s ↔
      0 < policyVisits swapState startFalse (1/2) (fun _ a => if a then -10 else 7) s :=
  softmax_visit_iff _ _ _ (by norm_num) (by norm_num) _ _ _

theorem no_need_for_full_support (θ : Bool → Bool → ℝ) :
    ¬ 0 < policyVisits stayState startFalse (1/2) θ true ∧
      0 < policyVisits swapState startFalse (1/2) θ true :=
  ⟨no_mass_on_missed _, reached_after_initialization _⟩

end Tests.ComparatorVisitsCanary
