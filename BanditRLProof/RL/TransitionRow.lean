import BanditRLProof.RL.TransitionDimension
import BanditRLProof.RL.RollInLaw
import BanditRLProof.RL.FeatureMeans
import BanditRLProof.RL.OccupancyCoordinates
import BanditRLProof.RL.DiscountedPath

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. The mean pair feature represents
the next state law and satisfies the unit norm bound.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem transition_row :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [MeasurableSingletonClass S] {d : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H h : ℕ)
    (φ : ℕ → S × A → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → S → EuclideanSpace ℝ (Fin d)) (B : ℝ) (π : F → ℕ → S → A),
    h < H → normalizedTransitions M H φ ψ B → (∀ f i, Measurable (π f i)) →
    let X := fun f => ∫ x, φ h x ∂pairLaw M μ (π f) h
    (∀ f, ‖X f‖ ≤ 1) ∧
    representsLaw (fun f => stateLaw M μ (π f) (h+1)) X (ψ h) := by
  intro S A F _ _ _ _ d M μ hp H h φ ψ B π hh ht hm X
  obtain ⟨hφ,hb,hp',_⟩ := ht.2 h hh
  have hv (f) := (occupancy_laws M μ (π f) (hm f) h).2.1
  constructor
  · intro f
    haveI := hv f
    exact (feature_means (pairLaw M μ (π f) h) _ hφ hb).2.1
  · intro f s
    let ν := pairLaw M μ (π f) h
    haveI : IsProbabilityMeasure ν := hv f
    have hs := measurableSet_singleton s
    have hi : Integrable (({s} : Set S).indicator (1 : S → ℝ)) (M.P h ∘ₘ ν) :=
      Integrable.of_finite
    change (M.P h ∘ₘ ν).real {s} = ⟪∫ x, φ h x ∂ν,ψ h s⟫
    rw [← integral_indicator_one hs,BanditRLProof.DiscountedRL.integral_after_kernel ν _ hi]
    simp_rw [integral_indicator_one hs,hp']
    rw [integral_inner (feature_means ν _ hφ hb).1,real_inner_comm]

end BanditRLProof.RL.BellmanRank
