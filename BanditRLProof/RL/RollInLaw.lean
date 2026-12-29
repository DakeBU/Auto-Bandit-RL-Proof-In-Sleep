import BanditRLProof.RL.StageModel
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-!
Agarwal et al., June 27, 2026. Chapter 8, p. 95. Deterministic measurable roll-in with
a probability initial law. The state law is the first marginal of the pair law.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Chronological state law of a deterministic policy from an initial measure. -/
def stateLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (π : ℕ → S → A) : ℕ → Measure S
  | 0 => μ
  | h+1 => M.P h ∘ₘ (stateLaw M μ π h).map (fun s => (s,π h s))

/-- Joint state and action law induced by the stage selector. -/
def pairLaw {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (π : ℕ → S → A) (h : ℕ) : Measure (S × A) :=
  (stateLaw M μ π h).map (fun s => (s,π h s))

theorem pair_marginal {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (π : ℕ → S → A) (h : ℕ)
    (hm : Measurable (π h)) :
    (pairLaw M μ π h).map Prod.fst = stateLaw M μ π h := by
  rw [pairLaw,Measure.map_map (f := fun s => (s,π h s))
    measurable_fst (measurable_id.prodMk hm)]
  exact Measure.map_id

theorem occupancy_laws :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → S → A), (∀ h, Measurable (π h)) → ∀ h,
    IsProbabilityMeasure (stateLaw M μ π h) ∧
    IsProbabilityMeasure (pairLaw M μ π h) ∧
    (pairLaw M μ π h).map Prod.fst = stateLaw M μ π h := by
  intro S A _ _ M μ _ π hm h
  have hp (i : ℕ) [IsProbabilityMeasure (stateLaw M μ π i)] :
      IsProbabilityMeasure (pairLaw M μ π i) :=
    Measure.isProbabilityMeasure_map (measurable_id.prodMk (hm i)).aemeasurable
  have hs : IsProbabilityMeasure (stateLaw M μ π h) := by
    induction h with
    | zero => rw [stateLaw]; infer_instance
    | succ i ih =>
      haveI := hp i
      change IsProbabilityMeasure (M.P i ∘ₘ pairLaw M μ π i)
      infer_instance
  exact ⟨hs,hp h,pair_marginal M μ π h (hm h)⟩

end BanditRLProof.RL.BellmanRank
