import BanditRLProof.RL.DoubleDeviation
import BanditRLProof.RL.UniformApproximation
import BanditRLProof.RL.QUniform
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101 and Lemma A.19, p. 197. Transfer the
corrected double supremum estimate to any indexed family of admissible pairs.
-/

open MeasureTheory BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem linear_event :
  ∀ {S A G : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (φ : S → A → EuclideanSpace ℝ (Fin d)) (r : S → A → ℝ)
    (ν : Measure (S × A × S)) [IsProbabilityMeasure ν] (W H p : ℝ) (m : ℕ)
    (u v : G → EuclideanSpace ℝ (Fin d)),
    0 ≤ W → 1 ≤ H → 0 < p → p < 1 → 0 < m →
    (∀ s a, ‖φ s a‖ ≤ 1) → (∀ s a, r s a ∈ Set.Icc 0 1) →
    let C := weights φ W H
    (∀ x ∈ C, ∀ y ∈ C, Measurable (qLoss φ r x y)) →
    (∀ g, u g ∈ C) → (∀ g, v g ∈ C) →
    uniformEvent ν (fun g => qLoss φ r (u g) (v g)) m p (qRadius d m W H p) := by
  intro S A G _ _ _ d φ r ν _ W H p m u v hw hh hp hp' hm hx hr C hf hu hv
  let F := fun (a b : ↥C) => qLoss φ r a.val b.val
  have hB : 0 ≤ 3*H := by positivity
  have hb (a b : ↥C) (z) : |F a b z| ≤ 3*H :=
    (loss_stability φ r W H hh hx hr _ a.property _ b.property z).1
  have hi (a b : ↥C) : Integrable (F a b) ν := by
    apply Integrable.of_bound (hf _ a.property _ b.property).aestronglyMeasurable (3*H)
    exact Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).trans_le (hb a b z)
  obtain ⟨E,he,hprob,hgood⟩ := q_uniform φ r ν W H p m hw hh hp hp' hm hx hr hf
  refine ⟨fun g => hi ⟨_,hu g⟩ ⟨_,hv g⟩,E,he,hprob,?_⟩
  intro D hD g
  exact (double_deviation ν D F _ hm hB hi hb ⟨_,hu g⟩ ⟨_,hv g⟩).trans (hgood D hD)

end BanditRLProof.RL.BellmanRank
