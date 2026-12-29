import BanditRLProof.RL.QOrder
import BanditRLProof.RL.FeatureUnion

/-!
Agarwal et al., June 27, 2026. Lemma A.20, pp. 198–199. Give an explicit multiplier for the Q bound when twice
the total failure budget is at most the number of feature indices.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem union_rate :
  ∀ {S A I : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [Nonempty I] {d : ℕ}
    (φ : I → S → A → EuclideanSpace ℝ (Fin d)) (r : S → A → ℝ)
    (ν : Measure (S × A × S)) [IsProbabilityMeasure ν] (W H p : ℝ) (m : ℕ),
    0 ≤ W → 1 ≤ H → 0 < p → p < 1 → 2*p ≤ Fintype.card I → 0 < m →
    (∀ i s a, ‖φ i s a‖ ≤ 1) → (∀ s a, r s a ∈ Icc 0 1) →
    let C := fun i => weights (φ i) W H
    (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, Measurable (qLoss (φ i) r u v)) →
    let μ := Measure.pi (fun _ : Fin m => ν)
    ∃ E : Set (Fin m → S × A × S), MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
      ∀ D ∈ E, (⨆ i, ⨆ u : ↥(C i), ⨆ v : ↥(C i),
        deviation ν (qLoss (φ i) r u.val v.val) D) ≤
        15 * qScale d m W H (p / Fintype.card I) := by
  intro S A I ms ma na fi ni d φ r ν prob W H p m hw hh hp hp' hcard hm hx hr C hf μ
  obtain ⟨E,he,hprob,hgood⟩ := feature_union φ r ν W H p m hw hh hp hp' hm hx hr hf
  have hi : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hq : p / (Fintype.card I:ℝ) ≤ 1/2 := (div_le_iff₀ hi).mpr (by linarith)
  exact ⟨E,he,hprob,fun X hX => (hgood X hX).trans
    (q_rate d m W H _ hm hw hh (div_pos hp hi) hq)⟩

end BanditRLProof.RL.UniformLoss
