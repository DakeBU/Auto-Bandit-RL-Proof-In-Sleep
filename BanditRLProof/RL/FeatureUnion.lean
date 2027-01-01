import BanditRLProof.RL.QUniform
import BanditRLProof.RL.SimultaneousEvent

/-!
Agarwal et al., June 27, 2026. Lemma A.20, pp. 198–199. Uniform deviation over a nonempty finite family of
feature maps, using the corrected Q-loss radius at a per-map failure budget.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem feature_union :
  ∀ {S A I : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype I] [Nonempty I] {d : ℕ}
    (φ : I → S → A → EuclideanSpace ℝ (Fin d)) (r : S → A → ℝ)
    (ν : Measure (S × A × S)) [IsProbabilityMeasure ν] (W H p : ℝ) (m : ℕ),
    0 ≤ W → 1 ≤ H → 0 < p → p < 1 → 0 < m →
    (∀ i s a, ‖φ i s a‖ ≤ 1) → (∀ s a, r s a ∈ Icc 0 1) →
    let C := fun i => weights (φ i) W H
    (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, Measurable (qLoss (φ i) r u v)) →
    let μ := Measure.pi (fun _ : Fin m => ν)
    ∃ E : Set (Fin m → S × A × S), MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
      ∀ D ∈ E, (⨆ i, ⨆ u : ↥(C i), ⨆ v : ↥(C i),
        deviation ν (qLoss (φ i) r u.val v.val) D) ≤
        qRadius d m W H (p / Fintype.card I) := by
  intro S A I ms ma na fi ni d φ r ν prob W H p m hw hh hp hp' hm hx hr C hf μ
  let G := fun (i : I) (D : Fin m → S × A × S) =>
    (⨆ u : ↥(C i), ⨆ v : ↥(C i), deviation ν (qLoss (φ i) r u.val v.val) D) ≤
      qRadius d m W H (p / Fintype.card I)
  have h (i : I) (q : ℝ) (hq : 0 < q) (hq' : q < 1) (he : q = p / Fintype.card I) :
      ∃ E : Set (Fin m → S × A × S), MeasurableSet E ∧ ENNReal.ofReal (1-q) ≤ μ E ∧
        ∀ D ∈ E, G i D := by
    subst q
    exact q_uniform (φ i) r ν W H _ m hw hh hq hq' hm (hx i) hr (hf i)
  obtain ⟨E,he,hprob,hgood⟩ := simultaneous μ p G hp hp' h
  exact ⟨E,he,hprob,fun D hD => ciSup_le (hgood D hD)⟩

end BanditRLProof.RL.UniformLoss
