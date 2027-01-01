import BanditRLProof.RL.UniformApproximation

/-!
Agarwal et al., June 27, 2026. Lemma A.18 and Assumption 8.5, pp. 197 and 99. Turn the
fixed-distribution estimate into a rate valid at all dates and laws.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Finite-class Hoeffding radius for a bounded real loss family. -/
def finiteRadius (B : ℝ) (n m : ℕ) (p : ℝ) : ℝ :=
  B * Real.sqrt (2 * Real.log (2 * (n:ℝ) / p) / m)

theorem bounded_class :
  ∀ {G Z : Type*} [MeasurableSpace Z] [Fintype G] [Nonempty G] (H : ℕ)
    (L : ℕ → G → Z → ℝ) (B : ℝ),
    0 ≤ B → (∀ h < H, ∀ g, Measurable (L h g) ∧ ∀ z, |L h g z| ≤ B) →
    uniformRate H L (finiteRadius B (Fintype.card G)) := by
  intro G Z _ _ _ H L B hB hL
  apply (uniform_approximation H L _).mpr
  intro m p hm hp hp' i hi ν hν
  obtain ⟨E,he,hu,hg⟩ := UniformLoss.finite_class ν m B p (L i) hm hB hp hp'
    (fun g => (hL i hi g).1) (fun g => (hL i hi g).2)
  refine ⟨?_,E,he,hu,fun D hd => ⟨(Set.finite_range _).bddAbove,hg D hd⟩⟩
  intro g
  exact Integrable.of_bound (hL i hi g).1.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact (hL i hi g).2 z)

end BanditRLProof.RL.BellmanRank
