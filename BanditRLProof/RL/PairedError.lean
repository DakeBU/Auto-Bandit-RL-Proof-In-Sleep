import BanditRLProof.RL.PairedResidual
import BanditRLProof.RL.FeatureBlocks

/-!
Agarwal et al., June 27, 2026. Proof correction for Proposition 8.9, p. 102. Pair the positive
successor feature mean with the optimal-minus-candidate coefficient.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem paired_error :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ψ : S → EuclideanSpace ℝ (Fin d))
    (q : ℕ → S × A → ℝ) (θ w θ₀ w₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (π : ℕ → S → A),
    Measurable φ → (∀ x, ‖φ x‖ ≤ 1) → Measurable ψ → (∀ s, ‖ψ s‖ ≤ 1) →
    pairedScores H φ ψ q θ w → pairedScores H φ ψ (atStage M H) θ₀ w₀ →
    (∀ i, Measurable (π i)) → ∀ h < H,
    let x := ∫ z, φ z ∂pairLaw M μ π h
    let y := ∫ s, ψ s ∂stateLaw M μ π (h+1)
    ‖featureBlocks x y‖ ≤ 2 ∧
      qError M μ H h π q = ⟪featureBlocks x y,
        featureBlocks (θ h - θ₀ h) (valueVector H w₀ (h+1) - valueVector H w (h+1))⟫ := by
  intro S A _ _ _ d M μ _ H φ ψ q θ w θ₀ w₀ π hp hφ hm hb hq ho hπ h hh x y
  haveI := (occupancy_laws M μ π hπ h).2.1
  let a := θ h - θ₀ h
  let b := valueVector H w (h+1) - valueVector H w₀ (h+1)
  obtain ⟨hi,hx,_⟩ := feature_means (pairLaw M μ π h) φ hp hφ
  obtain ⟨hy,hk⟩ := successor_features M μ π h ψ hπ hm hb
  refine ⟨(feature_blocks x y a b).2.trans ?_,?_⟩
  · exact (add_le_add hx hy).trans_eq (by norm_num)
  · have he := paired_residual M H φ ψ q θ w θ₀ w₀ hm hb hq ho h hh
    simp only [qError,he,blocks_inner]
    rw [integral_sub (hi.const_inner a) (hk b).1,integral_inner hi,(hk b).2,
      real_inner_comm a]
    change ⟪a,x⟫ - ⟪y,b⟫ = ⟪a,x⟫ + _
    rw [show valueVector H w₀ (h+1) - valueVector H w (h+1) = -b from
      (neg_sub _ _).symm,inner_neg_right,sub_eq_add_neg]

end BanditRLProof.RL.BellmanRank
