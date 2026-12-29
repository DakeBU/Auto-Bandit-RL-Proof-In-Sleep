import BanditRLProof.OnlineSplitEvents
import Tests.OnlineTrainingEvent
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineSplitEventsCanary

open BanditRL.OnlineRisk Tests.OnlineTrainingEventCanary

theorem dependent_events (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (A : Set Bool) (hm : MeasurableSet A) (h : 3/4 ≤ P.real A) :
    1/2 ≤ (P.prod Q).real (Prod.fst ⁻¹' A) := by
  have h1 : 1-1/4 ≤ P.real A := by linarith
  have h2 : 1-1/4 ≤ (P.prod Q).real (Prod.fst ⁻¹' A) := by
    rwa [measurePreserving_fst.measureReal_preimage hm.nullMeasurableSet]
  have u := (two_success_events P Q A _ hm (measurable_fst hm) (1/4) h1 h2).2
  rw [Set.inter_self] at u
  linarith

theorem vacuous_half (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : 1/2 ≤ P.real {true}) (k : 1/2 ≤ (P.prod Q).real {p | p.1 = false}) :
    0 ≤ (P.prod Q).real (Prod.fst ⁻¹' {true} ∩ {p | p.1 = false}) := by
  have u := (two_success_events P Q {true} {p | p.1 = false} (measurableSet_singleton _)
    (measurableSet_eq_fun measurable_fst measurable_const) (1/2) (by linarith) (by linarith)).2
  linarith

theorem two_predictions (a : ℕ → ℝ) (y e : ℝ) (h : y ≤ a 0 + e) (g : y ≤ a 1 + e) :
    y ≤ (a 0 + a 1) / 2 + e := by
  have hi : ∀ i : Fin 2, y ≤ a i.val + e := by
    intro i
    fin_cases i
    · exact h
    · exact g
  simpa [sum_range_succ] using compare_with_mean 2 a y e hi

theorem one_prediction (a : ℕ → ℝ) (y : ℝ) (h : y ≤ a 0 - 1) : y ≤ a 0 + (-1) := by
  simpa [sum_range_succ] using compare_with_mean 1 a y (-1) (by
    intro i
    rw [Subsingleton.elim i 0]
    exact h)

end Tests.OnlineSplitEventsCanary
