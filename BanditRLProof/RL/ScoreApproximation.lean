import BanditRLProof.RL.FiniteApproximation
import BanditRLProof.RL.BoundedResiduals
import BanditRLProof.RL.ImportanceResidual
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. Retain arbitrary nonempty measurable
actions for the unweighted loss and use the score bound at all active dates.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Unweighted residual as a family indexed by the candidate. -/
def scoreFamily {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H : ℕ) (q : G → ℕ → S × A → ℝ)
    (h : ℕ) (g : G) : (S × A) × S → ℝ :=
  Function.uncurry (residual M H h (q g))

theorem score_bound {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) {H : ℕ} {q : G → ℕ → S × A → ℝ} {ρ : G → ℕ → S → A}
    (hc : ∀ g, consistent H (q g) (ρ g)) (hb : ∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ))
    (h : ℕ) (hh : h < H) (g : G) (z : (S × A) × S) :
    |scoreFamily M H q h g z| ≤ 3*H := by
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (Nat.zero_le h).trans_lt hh
  exact ((loss_integrable M H h hh (q g) (ρ g) H (hc g) (hb g)).1 z.1 z.2).trans
    (by linarith)

theorem score_approximation :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype G] [Nonempty G] (M : Model S A) (H : ℕ)
    (q : G → ℕ → S × A → ℝ) (ρ : G → ℕ → S → A),
    (∀ g, consistent H (q g) (ρ g)) → (∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ)) →
    uniformRate H (scoreFamily M H q) (finiteRadius (3*H) (Fintype.card G)) := by
  intro G S A _ _ _ _ _ M H q ρ hc hb
  apply bounded_class H _ _ (by positivity)
  intro h hh g
  exact ⟨residual_measurable M h hh (hc g),score_bound M hc hb h hh g⟩

end BanditRLProof.RL.BellmanRank
