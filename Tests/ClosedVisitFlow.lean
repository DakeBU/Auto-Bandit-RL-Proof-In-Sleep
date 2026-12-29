import BanditRLProof.RL.ClosedVisitFlow
import Tests.VisitedSuccessor
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.ClosedVisitFlowCanary

open BanditRLProof.PolicyGradient Tests.VisitedSuccessorCanary

abbrev onlyFalse (b : Bool) : ℝ := if b then 0 else 1

theorem starts_inside (s : Bool) (h : 0 < startFalse.real {s}) : 0 < onlyFalse s := by
  cases s
  · norm_num [onlyFalse]
  · rw [second_initially_absent] at h
    exact (lt_irrefl _ h).elim

theorem stay_closed (x : Bool × Bool) (y : Bool)
    (hx : 0 < onlyFalse x.1) (h : 0 < 1/2 * (stayState x).real {y}) : 0 < onlyFalse y := by
  by_cases e : x.1 = y
  · rwa [← e]
  · simp [stayState,Kernel.deterministic_apply,measureReal_def,e] at h

theorem zero_missed_initial : primalCost startFalse (missedRow onlyFalse) = 0 :=
  missedRow_initial startFalse onlyFalse starts_inside

theorem null_measure : primalCost (0 : Measure Bool) (missedRow (fun _ => -1)) = 0 :=
  missedRow_initial _ _ (by simp)

theorem zero_transition (x : Bool × Bool) :
    0 * (∫ s, missedRow onlyFalse s ∂swapState x) ≤ 0 * missedRow onlyFalse x.1 :=
  missedRow_transition swapState 0 le_rfl onlyFalse (by simp) x

theorem staying_transition (x : Bool × Bool) :
    1/2 * (∫ s, missedRow onlyFalse s ∂stayState x) ≤ 1/2 * missedRow onlyFalse x.1 :=
  missedRow_transition stayState _ (by norm_num) onlyFalse stay_closed x

theorem zero_missed_flow (d : Bool × Bool → ℝ) (hd : inPoly stayState (1/2) startFalse d) :
    (∑ x, d x * missedRow onlyFalse x.1) = 0 :=
  closed_flow_zero stayState startFalse _ (by norm_num) (by norm_num) _ hd _ stay_closed starts_inside

theorem no_self_reach (d : Bool × Bool → ℝ) (hd : inPoly stayState (1/2) startFalse d) :
    ¬ 0 < visits d true := by
  intro ht
  have e := closed_flow_support stayState startFalse _ (by norm_num) (by norm_num)
    _ hd _ stay_closed starts_inside true ht
  norm_num [onlyFalse] at e

theorem no_future_at_zero (d : Bool × Bool → ℝ) (hd : inPoly swapState 0 startFalse d) :
    ¬ 0 < visits d true := by
  intro ht
  have e := closed_flow_support swapState startFalse 0 le_rfl zero_lt_one
    _ hd onlyFalse (by simp) starts_inside true ht
  norm_num [onlyFalse] at e

end Tests.ClosedVisitFlowCanary
