import BanditRLProof.RL.AverageResidual
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
Agarwal et al., June 27, 2026. Equations (8.1) and (8.2), pp. 96–97. Relate the sampled
residual under each observation law to its nested integral.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Triple law formed from roll-in states, a designated action and the dated transition. -/
def observationLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (h : ℕ) (π ρ : ℕ → S → A) : Measure ((S × A) × S) :=
  ((stateLaw M μ π h).map (fun s => (s,ρ h s))) ⊗ₘ M.P h

theorem observation_probability {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (h : ℕ)
    (π ρ : ℕ → S → A) (hp : ∀ i, Measurable (π i)) (hr : Measurable (ρ h)) :
    IsProbabilityMeasure (observationLaw M μ h π ρ) := by
  haveI := (occupancy_laws M μ π hp h).1
  haveI : IsProbabilityMeasure ((stateLaw M μ π h).map (fun s => (s,ρ h s))) :=
    Measure.isProbabilityMeasure_map (measurable_id.prodMk hr).aemeasurable
  unfold observationLaw
  infer_instance

theorem sample_errors :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H h : ℕ), h < H →
    ∀ (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ),
    (∀ i, Measurable (π i)) → consistent H q ρ →
    let L := Function.uncurry (residual M H h q)
    let ν := observationLaw M μ h π ρ
    let ξ := observationLaw M μ h π π
    IsProbabilityMeasure ν ∧ IsProbabilityMeasure ξ ∧
    (Integrable L ν → (∫ z, L z ∂ν) = vError M μ H h π ρ q) ∧
    (Integrable L ξ → (∫ z, L z ∂ξ) = qError M μ H h π q) := by
  intro S A _ _ _ M μ _ H h hh π ρ q hp hc L ν ξ
  haveI := (occupancy_laws M μ π hp h).1
  haveI := (occupancy_laws M μ π hp h).2.1
  haveI : IsProbabilityMeasure ((stateLaw M μ π h).map (fun s => (s,ρ h s))) :=
    Measure.isProbabilityMeasure_map (measurable_id.prodMk (hc.1 h)).aemeasurable
  refine ⟨observation_probability M μ h π ρ hp (hc.1 h),
    observation_probability M μ h π π hp (hp h),?_,?_⟩
  · intro hi
    unfold ν observationLaw at hi ⊢
    rw [Measure.integral_compProd hi]
    exact integral_map (φ := fun s => (s,ρ h s))
      (measurable_id.prodMk (hc.1 h)).aemeasurable
      (mean_measurable M hc h hh).aestronglyMeasurable
  · intro hi
    change Integrable L (pairLaw M μ π h ⊗ₘ M.P h) at hi
    exact Measure.integral_compProd hi

end BanditRLProof.RL.BellmanRank
