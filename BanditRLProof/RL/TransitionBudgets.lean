import BanditRLProof.RL.NormalizedValueRank
import BanditRLProof.RL.BoundedStepMean
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. Retain the dimension and give a
sufficient replacement budget. A conditional mean cap recovers the printed constants.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem transition_budgets :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype S] [MeasurableSingletonClass S] {d : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H : ℕ)
    (φ : ℕ → S × A → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → S → EuclideanSpace ℝ (Fin d)) (B : ℝ)
    (q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A),
    normalizedTransitions M H φ ψ B → (∀ g, consistent H (q g) (π g)) →
    (∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ)) →
    valueBudgets M μ H d q π (B*(2*(H:ℝ)+1)) ∧
    (0 < H → (∀ g h, h < H → ∀ s, |stepMean M H h (q g) (s,π g h s)| ≤ (H:ℝ)) →
      valueBudgets M μ H d q π (B*H)) := by
  intro S A F _ _ _ _ _ d M μ hp H φ ψ B q π ht hq hb
  constructor
  · refine normalized_value_rank M μ H φ ψ B q π _ ht hq hb ?_ ?_
    · exact le_add_of_nonneg_left (by positivity)
    · intro g h hh s
      exact bounded_step_mean M H h (q g) (π g) H hh (hq g) (hb g) _
  · intro hH hr
    exact normalized_value_rank M μ H φ ψ B q π H ht hq hb (by exact_mod_cast hH) hr

end BanditRLProof.RL.BellmanRank
