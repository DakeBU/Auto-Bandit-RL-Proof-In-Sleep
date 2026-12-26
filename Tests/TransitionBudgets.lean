import BanditRLProof.RL.TransitionBudgets

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.TransitionBudgetsCanary

theorem safe_budget (M : Model Unit Unit)
    (φ : ℕ → Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (ψ : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (ht : normalizedTransitions M 3 φ ψ 2)
    (q : Bool → ℕ → Unit × Unit → ℝ) (π : Bool → ℕ → Unit → Unit)
    (hc : ∀ g, consistent 3 (q g) (π g)) (hb : ∀ g h, h < 3 → ∀ x, |q g h x| ≤ (3:ℕ)) :
    valueBudgets M (Measure.dirac ()) 3 1 q π 14 := by
  have h := (transition_budgets M (Measure.dirac ()) 3 φ ψ 2 q π ht hc hb).1
  norm_num at h
  exact h

theorem smaller_budget (M : Model Unit Unit)
    (φ : ℕ → Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (ψ : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (ht : normalizedTransitions M 3 φ ψ 2)
    (q : Bool → ℕ → Unit × Unit → ℝ) (π : Bool → ℕ → Unit → Unit)
    (hc : ∀ g, consistent 3 (q g) (π g)) (hb : ∀ g h, h < 3 → ∀ x, |q g h x| ≤ (3:ℕ))
    (hr : ∀ g h, h < 3 → ∀ s, |stepMean M 3 h (q g) (s,π g h s)| ≤ (3:ℕ)) :
    valueBudgets M (Measure.dirac ()) 3 1 q π 6 := by
  have h := (transition_budgets M (Measure.dirac ()) 3 φ ψ 2 q π ht hc hb).2 (by decide) hr
  norm_num at h
  exact h

end Tests.TransitionBudgetsCanary
