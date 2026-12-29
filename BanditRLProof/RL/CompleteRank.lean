import BanditRLProof.RL.BackupWeights
import BanditRLProof.RL.LinearColumns

/-!
Agarwal et al., June 27, 2026. Proposition 8.4, p. 98. Prove the Q rank bound with
explicit factors and their norm budgets under the stated score cap.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem complete_rank :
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
    ∀ h < H, factors (fun f g => qError M μ H h (π f) (Q g))
      (fun f => ∫ x, φ x ∂pairLaw M μ (π f) h)
      (fun g => w g h - T h (w g (h+1))) 1 (max 1 (2*R)) := by
  intro S A F _ _ _ M μ _ H d φ R T w π hr hm hb ht h0 hw Q hq hc
  have hu (h : ℕ) (hh : h < H) (g : F) :=
    backup_weights M H φ R T (w g) hr hb ht (h0 g) (hw g) h hh
  exact linear_columns M μ H d φ Q π (fun h g => w g h - T h (w g (h+1)))
    H (2*R) hm hb hc hq (fun h hh g => (hu h hh g).1) (fun h hh g => (hu h hh g).2)

end BanditRLProof.RL.BellmanRank
