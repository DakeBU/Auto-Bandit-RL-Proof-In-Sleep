import BanditRLProof.RL.ScalarBudget
import Tests.ScalarTrial
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarBudgetCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarTrialCanary

theorem zero_signal (a : ℝ) (k : ℕ) : budgetCurve a k 0 = 2*((k:ℝ)/10000+1) := by
  simp [budgetCurve,errorCharge]

theorem small_k :
    (16:ℝ)/2500 < budgetCurve 0 16 0 := by
  rw [zero_signal]
  norm_num

theorem zero_eventual : ∀ᶠ k : ℕ in atTop,
    16 ≤ k ∧ (∫ m, budgetCurve 0 k m ∂(Measure.dirac (0:ℝ))) <
      Real.sqrt ((k:ℝ)^2)/2500 :=
  budget_limit _ _

theorem reflect (a m : ℝ) (k : ℕ) : budgetCurve a k (-m) = budgetCurve a k m := by
  simp [budgetCurve,abs_mul]

theorem integrable_everywhere (π : Measure ℝ) [IsProbabilityMeasure π] :
    Integrable (budgetCurve (-7) 16) π :=
  budget_integrable _ _ _

end Tests.ScalarBudgetCanary
