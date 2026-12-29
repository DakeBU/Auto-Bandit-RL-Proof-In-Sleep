import BanditRLProof.RL.VisitedSuccessor
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.VisitedSuccessorCanary

open BanditRLProof.PolicyGradient

abbrev swapState : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic (fun x => !x.1) (measurable_of_countable _)
abbrev stayState : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)
abbrev startFalse := Measure.dirac false
abbrev scoreRow : Bool → Bool → ℝ := 0

theorem false_mass : 0 < startFalse.real {false} := by
  rw [measureReal_def, Measure.dirac_apply_of_mem (Set.mem_singleton false), ENNReal.toReal_one]
  exact zero_lt_one

theorem second_initially_absent : startFalse.real {true} = 0 := by
  simp [startFalse,measureReal_def]

theorem flip_probability (a : Bool) : (swapState (false,a)).real {true} = 1 := by
  rw [swapState, Kernel.deterministic_apply]
  simp [measureReal_def]

theorem edge_case (d : Bool × Bool → ℝ) (hd : inPoly swapState (1/2) startFalse d) :
    (1/2) * d (false,true) ≤ visits d true := by
  have h := discount_edge_lower swapState startFalse (γ := 1/2) (by norm_num)
    (by norm_num) d hd (false,true) true
  rwa [flip_probability, mul_one] at h

theorem zero_edge (d : Bool × Bool → ℝ) (hd : inPoly swapState 0 startFalse d) :
    0 ≤ visits d true := by
  simpa using discount_edge_lower swapState startFalse le_rfl zero_lt_one d hd (false,true) true

theorem first_visit (θ : Bool → Bool → ℝ) : 0 < policyVisits swapState startFalse (1/2) θ false := by
  letI := softmax_table_markov θ
  exact visit_positive swapState (softmaxTable θ) startFalse (1/2) (by norm_num)
    (by norm_num) false false_mass

theorem both_choices (θ : Bool → Bool → ℝ) (a : Bool) :
    letI := softmax_table_markov θ
    0 < planMass swapState (1/2) startFalse (softmaxTable θ) (false,a) :=
  visited_action_positive _ _ _ (by norm_num) (by norm_num) _ _ (first_visit θ) _

theorem first_action_zero_discount (a : Bool) :
    letI := softmax_table_markov scoreRow
    0 < planMass swapState 0 startFalse (softmaxTable scoreRow) (false,a) := by
  letI := softmax_table_markov scoreRow
  exact visited_action_positive swapState startFalse 0 le_rfl zero_lt_one scoreRow false
    (visit_positive _ _ _ _ le_rfl zero_lt_one false false_mass) a

theorem reached_after_initialization (θ : Bool → Bool → ℝ) :
    0 < policyVisits swapState startFalse (1/2) θ true := by
  apply visited_successor_positive swapState startFalse (1/2) (by norm_num)
    (by norm_num) θ (false,true) true (first_visit θ)
  rw [flip_probability]
  norm_num

theorem no_discounted_edge (a : Bool) : ¬ 0 < 0 * (swapState (false,a)).real {true} := by
  simp

end Tests.VisitedSuccessorCanary
