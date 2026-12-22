import BanditRLProof.RL.BatchExpectation
import BanditRLProof.RL.ErrorObservations

/-!
Agarwal et al., June 27, 2026. Section 8.3.1, p. 98. For Q the action set can be
infinite and the samples may be dependent if each triple has the prescribed law.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem policy_batch :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H h m : ℕ),
    h < H → 0 < m → ∀ (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ),
    (∀ i, Measurable (π i)) → consistent H q ρ →
    let L := Function.uncurry (residual M H h q)
    let ξ := observationLaw M μ h π π
    ∀ (D : Measure (Fin m → (S × A) × S)) [IsProbabilityMeasure D],
    (∀ i, MeasurePreserving (Function.eval i) D ξ) → Integrable L ξ →
    Integrable (batchMean L) D ∧ (∫ d, batchMean L d ∂D) = qError M μ H h π q := by
  intro S A _ _ _ M μ _ H h m hh hm π ρ q hp hc L ξ D _ hd hi
  obtain ⟨hb,he⟩ := marginal_mean ξ D L hm hd hi
  exact ⟨hb,he.trans ((sample_errors M μ H h hh π ρ q hp hc).2.2.2 hi)⟩

end BanditRLProof.RL.BellmanRank
