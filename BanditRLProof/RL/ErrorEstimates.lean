import BanditRLProof.RL.PolicyBatch
import BanditRLProof.RL.ValueUnbiased

/-!
Agarwal et al., June 27, 2026. Section 8.3.1, pp. 98–99. Each of the two positive-size
product batches estimates its own average error, under separate integrability premises.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem error_estimates :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (H h m : ℕ), h < H → 0 < m →
    ∀ (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ),
    (∀ i, Measurable (π i)) → consistent H q ρ →
    let L := Function.uncurry (residual M H h q)
    let W := importanceLoss M H h ρ q
    let ξ := observationLaw M μ h π π
    let ν := explorationLaw M μ h π
    let D := Measure.pi (fun _ : Fin m => ξ)
    let E := Measure.pi (fun _ : Fin m => ν)
    (Integrable L ξ →
      Integrable (batchMean L) D ∧ (∫ d, batchMean L d ∂D) = qError M μ H h π q) ∧
    (Integrable L (observationLaw M μ h π ρ) →
      Integrable (batchMean W) E ∧ (∫ d, batchMean W d ∂E) = vError M μ H h π ρ q) := by
  intro S A _ _ _ _ _ M μ _ H h m hh hm π ρ q hp hc L W ξ ν D E
  haveI : IsProbabilityMeasure ξ := observation_probability M μ h π π hp (hp h)
  haveI : IsProbabilityMeasure ν := (exploration_measure M μ h π ρ hp (hc.1 h)).1
  refine ⟨policy_batch M μ H h m hh hm π ρ q hp hc D
    (measurePreserving_eval (fun _ : Fin m => ξ)),?_⟩
  intro hi
  obtain ⟨hw,he⟩ := value_mean M μ H h hh π ρ q hp hc
  obtain ⟨hb,hb'⟩ := batch_expectation ν W m hm (hw.mpr hi)
  exact ⟨hb,hb'.trans (he (hw.mpr hi))⟩

end BanditRLProof.RL.BellmanRank
