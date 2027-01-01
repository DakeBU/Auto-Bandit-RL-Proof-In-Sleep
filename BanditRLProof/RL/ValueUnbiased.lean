import BanditRLProof.RL.ImportanceResidual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
Agarwal et al., June 27, 2026. Section 8.3.1, p. 99. The weighted residual has the V
mean and is integrable precisely when the target residual is integrable.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem value_mean :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (H h : ℕ), h < H →
    ∀ (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ),
    (∀ i, Measurable (π i)) → consistent H q ρ →
    let W := importanceLoss M H h ρ q
    let ν := explorationLaw M μ h π
    (Integrable W ν ↔
      Integrable (Function.uncurry (residual M H h q)) (observationLaw M μ h π ρ)) ∧
    (Integrable W ν → (∫ z, W z ∂ν) = vError M μ H h π ρ q) := by
  intro S A _ _ _ _ _ M μ _ H h hh π ρ q hp hc W ν
  obtain ⟨_,hw,hf,he⟩ := exploration_measure M μ h π ρ hp (hc.1 h)
  let L := Function.uncurry (residual M H h q)
  have ht : ∀ᵐ z ∂ν, propensityWeight h ρ z < ∞ := Filter.Eventually.of_forall hf
  have hi : Integrable W ν ↔ Integrable L (observationLaw M μ h π ρ) := by
    rw [← he]
    exact (integrable_withDensity_iff_integrable_smul' hw ht (g := L)).symm
  refine ⟨hi,fun hW => ?_⟩
  have hmean := (sample_errors M μ H h hh π ρ q hp hc).2.2.1 (hi.mp hW)
  rw [← he] at hmean
  exact (integral_withDensity_eq_integral_toReal_smul hw ht L).symm.trans hmean

end BanditRLProof.RL.BellmanRank
