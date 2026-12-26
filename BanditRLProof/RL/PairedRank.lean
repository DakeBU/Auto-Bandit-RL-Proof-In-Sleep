import BanditRLProof.RL.PairedError
import BanditRLProof.RL.LinearColumns

/-!
Agarwal et al., June 27, 2026. Proposition 8.9, pp. 101 and 102. Two linear representations
give Q rank at most twice the feature dimension with a corrected column.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem paired_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H d : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ψ : S → EuclideanSpace ℝ (Fin d))
    (q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A)
    (θ w : F → ℕ → EuclideanSpace ℝ (Fin d)) (θ₀ w₀ : ℕ → EuclideanSpace ℝ (Fin d))
    (B C : ℝ),
    Measurable φ → (∀ x, ‖φ x‖ ≤ 1) → Measurable ψ → (∀ s, ‖ψ s‖ ≤ 1) →
    pairedScores H φ ψ (atStage M H) θ₀ w₀ →
    (∀ g, consistent H (q g) (π g)) → (∀ g, pairedScores H φ ψ (q g) (θ g) (w g)) →
    (∀ g h, h < H → ‖θ g h‖ ≤ B ∧ ‖w g h‖ ≤ C) →
    qRank M μ H (2*d) q π ∧
    ∀ h < H, factors (fun f g => qError M μ H h (π f) (q g))
      (fun f => featureBlocks (∫ z, φ z ∂pairLaw M μ (π f) h)
        (∫ s, ψ s ∂stateLaw M μ (π f) (h+1)))
      (fun g => featureBlocks (θ g h - θ₀ h)
        (valueVector H w₀ (h+1) - valueVector H (w g) (h+1)))
      2 (max 1 (B + ‖θ₀ h‖ + (‖valueVector H w₀ (h+1)‖ + max 0 C))) := by
  intro S A F _ _ _ M μ hμ H d φ ψ q π θ w θ₀ w₀ B C hp hφ hm hψ ho hc hq hb
  have hh (h : ℕ) (ht : h < H) : factors (fun f g => qError M μ H h (π f) (q g))
      (fun f => featureBlocks (∫ z, φ z ∂pairLaw M μ (π f) h)
        (∫ s, ψ s ∂stateLaw M μ (π f) (h+1)))
      (fun g => featureBlocks (θ g h - θ₀ h)
        (valueVector H w₀ (h+1) - valueVector H (w g) (h+1)))
      2 (max 1 (B + ‖θ₀ h‖ + (‖valueVector H w₀ (h+1)‖ + max 0 C))) := by
    have hf (f g) := paired_error M μ H φ ψ (q g) (θ g) (w g) θ₀ w₀
      (π f) hp hφ hm hψ (hq g) ho (hc f).1 h ht
    refine ⟨by norm_num,le_max_left _ _,fun f => (hf f f).1,?_,fun f g => (hf f g).2⟩
    intro g
    have hv : ‖valueVector H (w g) (h+1)‖ ≤ max 0 C := by
      unfold valueVector
      split
      · next hi => exact (hb g _ hi).2.trans (le_max_right _ _)
      · rw [norm_zero]; exact le_max_left _ _
    apply le_trans _ (le_max_right _ _)
    apply (feature_blocks _ _ (θ g h) (w g h)).2.trans
    exact add_le_add ((norm_sub_le _ _).trans (add_le_add_left (hb g h ht).1 _))
      ((norm_sub_le _ _).trans (add_le_add_right hv _))
  refine ⟨?_,hh⟩
  rw [two_mul]
  refine ⟨hμ,hc,?_,fun h ht => ⟨_,_,_,_,hh h ht⟩⟩
  intro h ht f g
  have hu (i : ℕ) (hi : i < H) (x : S × A) : |q g i x| ≤ B := by
    rw [(hq g i hi).1]
    exact (abs_real_inner_le_norm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (hφ x)).trans (hb g i hi).1)
  exact (loss_integrable M H h ht (q g) (π g) B (hc g) hu).2 _
    (observation_probability M μ h (π f) (π f) (hc f).1 ((hc f).1 h))

end BanditRLProof.RL.BellmanRank
