import BanditRLProof.RL.GreedyScores
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Agarwal et al., June 27, 2026. Proposition 8.9, p. 101. Agreement of linear scores with
their value model up to the terminal zero.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- A linear score and a linear state value equal to its action envelope at each active date. -/
def pairedScores {S A : Type*} {d : ℕ} (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ψ : S → EuclideanSpace ℝ (Fin d))
    (q : ℕ → S × A → ℝ) (θ w : ℕ → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ h < H, (∀ x, q h x = ⟪θ h,φ x⟫) ∧ ∀ s, envelope (q h) s = ⟪w h,ψ s⟫

/-- A value coefficient sequence extended by zero from the terminal date onward. -/
def valueVector {d : ℕ} (H : ℕ) (w : ℕ → EuclideanSpace ℝ (Fin d)) (h : ℕ) :=
  if h < H then w h else 0

theorem paired_scores :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ψ : S → EuclideanSpace ℝ (Fin d))
    (q : ℕ → S × A → ℝ) (θ w θ₀ w₀ : ℕ → EuclideanSpace ℝ (Fin d)),
    pairedScores H φ ψ q θ w → pairedScores H φ ψ (atStage M H) θ₀ w₀ →
    ∀ h ≤ H, ∀ s,
      predicted H q h s = ⟪valueVector H w h,ψ s⟫ ∧
      envelope (atStage M H h) s = ⟪valueVector H w₀ h,ψ s⟫ := by
  intro S A _ _ _ d M H φ ψ q θ w θ₀ w₀ hq ho h hh s
  rcases hh.eq_or_lt with rfl|hlt
  · simp [predicted,valueVector,(switch_seed M h).1,envelope]
  · simpa only [predicted,valueVector,if_pos hlt] using
      And.intro ((hq h hlt).2 s) ((ho h hlt).2 s)

end BanditRLProof.RL.BellmanRank
