import BanditRLProof.RL.BatchExpectation
import BanditRLProof.RL.FiniteLoss

/-!
Agarwal et al., June 27, 2026. Assumption 8.5, p. 99. Encode simultaneous estimation on a
measurable good set. Include the upper-bound condition for a real supremum.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- A measurable event of sufficient mass that works for every integrable candidate loss. -/
def uniformEvent {G Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (L : G → Z → ℝ) (m : ℕ) (p b : ℝ) : Prop :=
  (∀ g, Integrable (L g) ν) ∧
  ∃ E : Set (Fin m → Z), MeasurableSet E ∧
    ENNReal.ofReal (1-p) ≤ Measure.pi (fun _ : Fin m => ν) E ∧
    ∀ D ∈ E, ∀ g, |batchMean (L g) D - ∫ z, L g z ∂ν| ≤ b

/-- A common rate over positive batch sizes, confidence levels, dates and data laws. -/
def uniformRate {G Z : Type*} [MeasurableSpace Z] (H : ℕ)
    (L : ℕ → G → Z → ℝ) (ε : ℕ → ℝ → ℝ) : Prop :=
  ∀ (m : ℕ) (p : ℝ), 0 < m → 0 < p → p < 1 → ∀ h < H,
    ∀ (ν : Measure Z) [IsProbabilityMeasure ν], uniformEvent ν (L h) m p (ε m p)

theorem uniform_approximation :
  ∀ {G Z : Type*} [MeasurableSpace Z] [Nonempty G] (H : ℕ)
    (L : ℕ → G → Z → ℝ) (ε : ℕ → ℝ → ℝ),
    uniformRate H L ε ↔
    ∀ (m : ℕ) (p : ℝ), 0 < m → 0 < p → p < 1 → ∀ h < H,
    ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
    (∀ g, Integrable (L h g) ν) ∧
    ∃ E : Set (Fin m → Z), MeasurableSet E ∧
      ENNReal.ofReal (1-p) ≤ Measure.pi (fun _ : Fin m => ν) E ∧
      ∀ D ∈ E, BddAbove (Set.range fun g => UniformLoss.deviation ν (L h g) D) ∧
        (⨆ g, UniformLoss.deviation ν (L h g) D) ≤ ε m p := by
  intro G Z _ _ H L ε
  constructor
  · intro h m p hm hp hp' i hi ν hν
    obtain ⟨hg,E,he,hu,hb⟩ := h m p hm hp hp' i hi ν
    refine ⟨hg,E,he,hu,fun D hd => ⟨⟨ε m p,?_⟩,ciSup_le (fun g => hb D hd g)⟩⟩
    rintro a ⟨g,rfl⟩
    exact hb D hd g
  · intro h m p hm hp hp' i hi ν hν
    obtain ⟨hg,E,he,hu,hb⟩ := h m p hm hp hp' i hi ν
    exact ⟨hg,E,he,hu,fun D hd g =>
      (le_ciSup (f := fun g => UniformLoss.deviation ν (L i g) D) (hb D hd).1 g).trans
        (hb D hd).2⟩

end BanditRLProof.RL.BellmanRank
