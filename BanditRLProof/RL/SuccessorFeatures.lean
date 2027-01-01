import BanditRLProof.RL.PolicyMean
import BanditRLProof.RL.FeatureMeans

/-!
Agarwal et al., June 27, 2026. Proposition 8.9, p. 102. Average a conditional successor
feature pairing using the actual next-state law.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem feature_integrable {S : Type*} [MeasurableSpace S] {d : ℕ}
    (ψ : S → EuclideanSpace ℝ (Fin d)) (hm : Measurable ψ) (hb : ∀ s, ‖ψ s‖ ≤ 1)
    (ν : Measure S) [IsProbabilityMeasure ν] : Integrable ψ ν :=
  Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)

theorem successor_features :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → S → A) (h : ℕ) (ψ : S → EuclideanSpace ℝ (Fin d)),
    (∀ i, Measurable (π i)) → Measurable ψ → (∀ s, ‖ψ s‖ ≤ 1) →
    let y := ∫ s, ψ s ∂stateLaw M μ π (h+1)
    ‖y‖ ≤ 1 ∧ ∀ b : EuclideanSpace ℝ (Fin d),
      let k := fun x => ∫ s, ⟪b,ψ s⟫ ∂M.P h x
      Integrable k (pairLaw M μ π h) ∧
        (∫ x, k x ∂pairLaw M μ π h) = ⟪y,b⟫ := by
  intro S A _ _ d M μ _ π h ψ hπ hm hb y
  haveI := (occupancy_laws M μ π hπ h).2.1
  haveI := (occupancy_laws M μ π hπ (h+1)).1
  constructor
  · simpa using norm_integral_le_of_norm_le_const (μ := stateLaw M μ π (h+1))
      (f := ψ) (C := 1) (Filter.Eventually.of_forall hb)
  intro b k
  have hi := feature_integrable ψ hm hb (stateLaw M μ π (h+1))
  constructor
  · have hk : Measurable k :=
      ((measurable_const.inner hm).stronglyMeasurable.integral_kernel).measurable
    apply Integrable.of_bound hk.aestronglyMeasurable ‖b‖
    filter_upwards with x
    have hu (s) : ‖⟪b,ψ s⟫‖ ≤ ‖b‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm b _).trans
        (mul_le_of_le_one_right (norm_nonneg b) (hb s))
    simpa using norm_integral_le_of_norm_le_const (μ := M.P h x)
      (f := fun s => ⟪b,ψ s⟫) (C := ‖b‖) (Filter.Eventually.of_forall hu)
  · unfold k y
    rw [← next_mean M μ π hπ h (fun s => ⟪b,ψ s⟫) (hi.const_inner b),
      integral_inner hi,real_inner_comm]

end BanditRLProof.RL.BellmanRank
