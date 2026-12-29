import BanditRLProof.RL.PairedResidual

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.PairedResidualCanary

theorem last_pair {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (φ : S × A → EuclideanSpace ℝ (Fin 2))
    (ψ : S → EuclideanSpace ℝ (Fin 2)) (q : ℕ → S × A → ℝ)
    (θ w θ₀ w₀ : ℕ → EuclideanSpace ℝ (Fin 2))
    (hm : Measurable ψ) (hb : ∀ s, ‖ψ s‖ ≤ 1)
    (hq : pairedScores 3 φ ψ q θ w) (ho : pairedScores 3 φ ψ (atStage M 3) θ₀ w₀)
    (x : S × A) : stepMean M 3 2 q x = ⟪θ 2 - θ₀ 2,φ x⟫ := by
  simpa [valueVector] using
    paired_residual M 3 φ ψ q θ w θ₀ w₀ hm hb hq ho 2 (by decide) x

theorem successor_swap {d : ℕ} (v u s : EuclideanSpace ℝ (Fin d)) :
    -⟪v-u,s⟫ = ⟪u-v,s⟫ := by
  rw [← inner_neg_left,neg_sub]

end Tests.PairedResidualCanary
