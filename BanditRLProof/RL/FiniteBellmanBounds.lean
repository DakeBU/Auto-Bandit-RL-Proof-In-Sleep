import BanditRLProof.RL.WeightedApproximation
import BanditRLProof.RL.AllocatedError

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. The two estimation bounds have
separate good events for each stage and law. This step concerns one batch.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem finite_bellman_bounds :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype G] [Nonempty G] (M : Model S A)
    (H T m : ℕ) (δ : ℝ) (q : G → ℕ → S × A → ℝ) (ρ : G → ℕ → S → A),
    0 < H → 0 < T → 0 < m → 0 < δ → δ < 1 →
    (∀ g, consistent H (q g) (ρ g)) → (∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ)) →
    ∀ h < H, ∀ (ν : Measure ((S × A) × S)) [IsProbabilityMeasure ν],
    let p := δ / (T * (H:ℝ))
    let b := Real.sqrt (2 * Real.log (2 * Fintype.card G * T * (H:ℝ) / δ) / m)
    uniformEvent ν (scoreFamily M H q h) m p (3*H*b) ∧
    uniformEvent ν (weightedFamily M H q ρ h) m p (3*Fintype.card A*H*b) := by
  intro G S A _ _ _ _ _ _ _ M H T m δ q ρ hH hT hm hd hd' hc hb h hh ν hν p b
  exact ⟨allocated_error H _ _ T m δ (score_approximation M H q ρ hc hb)
    hH hT hm hd hd' h hh ν,
    allocated_error H _ _ T m δ (weighted_approximation M H q ρ hc hb)
    hH hT hm hd hd' h hh ν⟩

end BanditRLProof.RL.BellmanRank
