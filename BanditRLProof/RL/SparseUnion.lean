import BanditRLProof.RL.SubsetCount
import BanditRLProof.RL.FeatureUnion

/-!
Agarwal et al., June 27, 2026. Sparse specialization of Lemma A.20, p. 199, for the corrected Q estimate.
The single-stage conclusion keeps both approximation costs for every failure budget.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- Single-stage corrected Q radius using the log bound on the number of coordinate subsets. -/
def sparseRadius (D s m : ℕ) (W H p : ℝ) : ℝ :=
  3 * H * Real.sqrt (2 * (2 * (s:ℝ) * Real.log (1 + 4 * W * m) +
    s * Real.log (Real.exp 1 * D / s) + Real.log (2 / p)) / m) + 2 / m

theorem sparse_union :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    {D s : ℕ} (φ : ↥(choices D s) → S → A → EuclideanSpace ℝ (Fin s)) (r : S → A → ℝ)
    (ν : Measure (S × A × S)) [IsProbabilityMeasure ν] (W H p : ℝ) (m : ℕ),
    0 < s → s ≤ D → 0 ≤ W → 1 ≤ H → 0 < p → p < 1 → 0 < m →
    (∀ i x a, ‖φ i x a‖ ≤ 1) → (∀ x a, r x a ∈ Icc 0 1) →
    let C := fun i => weights (φ i) W H
    (∀ i, ∀ u ∈ C i, ∀ v ∈ C i, Measurable (qLoss (φ i) r u v)) →
    let μ := Measure.pi (fun _ : Fin m => ν)
    ∃ E : Set (Fin m → S × A × S), MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
      ∀ X ∈ E, (⨆ i, ⨆ u : ↥(C i), ⨆ v : ↥(C i),
        deviation ν (qLoss (φ i) r u.val v.val) X) ≤
        sparseRadius D s m W H p := by
  intro S A ms ma na D s φ r ν prob W H p m hs hD hw hh hp hp' hm hx hr C hf μ
  obtain ⟨hne,_,hlog⟩ := count_subsets D s hs hD
  let I := choices D s
  haveI : Nonempty ↥I := by
    obtain ⟨i,hi⟩ := hne
    exact ⟨⟨i,hi⟩⟩
  obtain ⟨E,he,hprob,hgood⟩ := feature_union φ r ν W H p m hw hh hp hp' hm hx hr hf
  have hi : 0 < (I.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨E,he,hprob,fun X hX => (hgood X hX).trans ?_⟩
  unfold qRadius sparseRadius
  rw [Fintype.card_coe, show (2:ℝ)/(p/I.card) = I.card * (2/p) by field_simp,
    Real.log_mul hi.ne' (by positivity)]
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  linarith

end BanditRLProof.RL.UniformLoss
