import BanditRLProof.RL.CompleteRank
import BanditRLProof.RL.LinearApproximation

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101. Combine the dimension and explicit
Q factors of Proposition 8.4 with the sufficient statistical estimate.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem complete_approximation :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H d : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : F → ℕ → EuclideanSpace ℝ (Fin d)) (π : F → ℕ → S → A),
    0 ≤ R → Measurable φ → (∀ x, ‖φ x‖ ≤ 1) → boundedBackups M H φ R T →
    (∀ g, w g H = 0) → (∀ g h, h < H → ‖w g h‖ ≤ R) →
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    (∀ g h, h < H → ∀ x, |Q g h x| ≤ (H:ℝ)) → (∀ g, consistent H (Q g) (π g)) →
    qRank M μ H d Q π ∧
    uniformRate H (scoreFamily M H Q) (fun m p => qRadius d m R H p) ∧
    ∀ h < H, factors (fun f g => qError M μ H h (π f) (Q g))
      (fun f => ∫ x, φ x ∂pairLaw M μ (π f) h)
      (fun g => w g h - T h (w g (h+1))) 1 (max 1 (2*R)) := by
  intro S A F _ _ _ M μ _ H d φ R T w π hr hm hb ht h0 hw Q hq hc
  obtain ⟨hR,hf⟩ := complete_rank M μ H d φ R T w π hr hm hb ht h0 hw hq hc
  exact ⟨hR,linear_approximation M H d φ R T w hr hm hb ht h0 hw hq,hf⟩

end BanditRLProof.RL.BellmanRank
