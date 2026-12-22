import BanditRLProof.RL.ActionBellmanRank
import BanditRLProof.RL.FeatureMeans
import BanditRLProof.RL.BoundedResiduals

/-!
Agarwal et al., June 27, 2026. Propositions 8.3 and 8.4, pp. 97–98. The mean feature
and the linear coefficient of the average residual give the Q factors.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem linear_columns :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H d : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (Q : F → ℕ → S × A → ℝ)
    (π : F → ℕ → S → A) (U : ℕ → F → EuclideanSpace ℝ (Fin d)) (B C : ℝ),
    Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
    (∀ g, consistent H (Q g) (π g)) → (∀ g h, h < H → ∀ x, |Q g h x| ≤ B) →
    (∀ h < H, ∀ g, ‖U h g‖ ≤ C) →
    (∀ h < H, ∀ g x, stepMean M H h (Q g) x = ⟪U h g,φ x⟫) →
    qRank M μ H d Q π ∧
    ∀ h < H, factors (fun f g => qError M μ H h (π f) (Q g))
      (fun f => ∫ x, φ x ∂pairLaw M μ (π f) h) (U h) 1 (max 1 C) := by
  intro S A F _ _ _ M μ hp H d φ Q π U B C hm hb hc hq hu he
  have hx (h : ℕ) (hh : h < H) :
      factors (fun f g => qError M μ H h (π f) (Q g))
        (fun f => ∫ x, φ x ∂pairLaw M μ (π f) h) (U h) 1 (max 1 C) := by
    have hi (f : F) : IsProbabilityMeasure (pairLaw M μ (π f) h) :=
      (occupancy_laws M μ _ (hc f).1 h).2.1
    refine ⟨le_rfl,le_max_left _ _,?_,fun g => (hu h hh g).trans (le_max_right _ _),?_⟩
    · intro f
      haveI := hi f
      exact (feature_means (pairLaw M μ (π f) h) φ hm hb).2.1
    · intro f g
      haveI := hi f
      have hmean := (feature_means (pairLaw M μ (π f) h) φ hm hb).2.2 (U h g)
      simpa only [qError,he h hh g,table_inner] using hmean
  refine ⟨⟨hp,hc,?_,fun h hh => ⟨_,_,1,max 1 C,hx h hh⟩⟩,hx⟩
  intro h hh f g
  exact (loss_integrable M H h hh (Q g) (π g) B (hc g) (hq g)).2 _
    (observation_probability M μ h (π f) (π f) (hc f).1 ((hc f).1 h))

end BanditRLProof.RL.BellmanRank
