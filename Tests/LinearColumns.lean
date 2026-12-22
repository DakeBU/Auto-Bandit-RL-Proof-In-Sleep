import BanditRLProof.RL.LinearColumns

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.LinearColumnsCanary

theorem null_columns {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (H : ℕ) (Q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A) (B : ℝ)
    (hc : ∀ g, consistent H (Q g) (π g)) (hq : ∀ g h, h < H → ∀ x, |Q g h x| ≤ B)
    (he : ∀ h < H, ∀ g x, stepMean M H h (Q g) x = 0) :
    qRank M μ H 0 Q π := by
  exact (linear_columns M μ H 0 (fun _ => 0) Q π (fun _ _ => 0) B 0
    measurable_const (by simp) hc hq (by simp) (by simpa using he)).1

theorem first_mean {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (π : ℕ → S → A) (hp : ∀ h, Measurable (π h)) {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) :
    ‖∫ x, φ x ∂pairLaw M μ π 0‖ ≤ 1 := by
  haveI := (occupancy_laws M μ π hp 0).2.1
  exact (feature_means (pairLaw M μ π 0) φ hm hb).2.1

end Tests.LinearColumnsCanary
