import BanditRLProof.RL.StageModel
import BanditRLProof.RL.EuclideanFactors
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. A probability transition at a
positive horizon gives a nonzero feature dimension on nonempty spaces.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Stagewise representation of transition probabilities with unit pair features and a common weighted-sum bound. -/
def normalizedTransitions {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] {d : ℕ} (M : Model S A) (H : ℕ)
    (φ : ℕ → S × A → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → S → EuclideanSpace ℝ (Fin d)) (B : ℝ) : Prop :=
  1 ≤ B ∧ ∀ h < H, Measurable (φ h) ∧ (∀ x, ‖φ h x‖ ≤ 1) ∧
    (∀ x s, (M.P h x).real {s} = ⟪ψ h s,φ h x⟫) ∧
    ∀ (v : S → ℝ) (c : ℝ), 0 ≤ c → (∀ s, |v s| ≤ c) →
      ‖∑ s, v s • ψ h s‖ ≤ B*c

theorem transition_dimension :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty S] [Nonempty A]
    [Fintype S] [MeasurableSingletonClass S] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : ℕ → S × A → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → S → EuclideanSpace ℝ (Fin d)) (B : ℝ),
    0 < H → normalizedTransitions M H φ ψ B → 0 < d := by
  intro S A _ _ _ _ _ _ d M H φ ψ B hh ht
  obtain ⟨x⟩ := (inferInstance : Nonempty (S × A))
  by_contra! he
  have he' := Nat.eq_zero_of_le_zero he
  subst d
  have hz : φ 0 x = 0 := Subsingleton.elim _ _
  have hp (s) : (M.P 0 x).real {s} = 0 := by
    rw [(ht.2 0 hh).2.2.1 x s,hz,inner_zero_right]
  have hint : (∫ _s, (1:ℝ) ∂M.P 0 x) = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp [hp]
  simp at hint

end BanditRLProof.RL.BellmanRank
