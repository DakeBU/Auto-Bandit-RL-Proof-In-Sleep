import BanditRLProof.RL.ScalarHistory
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Choose a measurable best action by checking the sign of the scalar parameter.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def bestEnd (l h m : ℝ) : ℝ := if 0 ≤ m then h else l

theorem best_end_measurable (l h : ℝ) :
    Measurable (bestEnd l h) := by
  exact Measurable.ite (measurableSet_le measurable_const measurable_id)
    measurable_const measurable_const

theorem best_end_optimal (D : Set ℝ) (l h m : ℝ)
    (hl : l ∈ D) (hh : h ∈ D) (he : ∀ z ∈ D, l ≤ z ∧ z ≤ h) :
    bestEnd l h m ∈ D ∧ ∀ z ∈ D, m*z ≤ m*bestEnd l h m := by
  unfold bestEnd
  split_ifs with hm
  · exact ⟨hh,fun z hz => mul_le_mul_of_nonneg_left (he z hz).2 hm⟩
  · exact ⟨hl,fun z hz => mul_le_mul_of_nonpos_left (he z hz).1 (le_of_not_ge hm)⟩

end BanditRLProof.RL.FixedPrior
