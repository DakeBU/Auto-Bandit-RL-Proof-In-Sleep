import BanditRLProof.RL.UniformApproximation
import Mathlib.MeasureTheory.Constructions.Pi

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101. A samplewise measurable pullback
preserves the probability and uniformity of the estimation event.
-/

open MeasureTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem pull_event :
  ∀ {Z Y G : Type*} [MeasurableSpace Z] [MeasurableSpace Y] (ν : Measure Z)
    [IsProbabilityMeasure ν] (f : Z → Y) (L : G → Y → ℝ) (m : ℕ) (p b : ℝ),
    Measurable f → uniformEvent (ν.map f) L m p b →
    uniformEvent ν (fun g z => L g (f z)) m p b := by
  intro Z Y G _ _ ν hν f L m p b hf h
  obtain ⟨hi,E,hE,hm,he⟩ := h
  let P := Measure.pi (fun _ : Fin m => ν)
  let T := fun (D : Fin m → Z) (i : Fin m) => f (D i)
  have ht : Measurable T := measurable_pi_lambda _ fun i => hf.comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have ht' : P.map T = Measure.pi (fun _ : Fin m => ν.map f) :=
    Measure.pi_map_pi (μ := fun _ : Fin m => ν) (f := fun _ => f) (fun _ => hf.aemeasurable)
  rw [← ht',Measure.map_apply ht hE] at hm
  refine ⟨fun g => (integrable_map_measure (hi g).1 hf.aemeasurable).mp (hi g),
    T ⁻¹' E,hE.preimage ht,hm,?_⟩
  intro D hD g
  have hu := he (T D) hD g
  rw [integral_map hf.aemeasurable (hi g).1] at hu
  exact hu

end BanditRLProof.RL.BellmanRank
