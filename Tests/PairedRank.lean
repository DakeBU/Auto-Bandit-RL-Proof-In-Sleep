import BanditRLProof.RL.PairedRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.PairedRankCanary

theorem four_coordinates {S A G : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (s : S) (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin 2)) (ψ : S → EuclideanSpace ℝ (Fin 2))
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A)
    (θ w : G → ℕ → EuclideanSpace ℝ (Fin 2)) (θ₀ w₀ : ℕ → EuclideanSpace ℝ (Fin 2))
    (hp : Measurable φ) (hφ : ∀ x, ‖φ x‖ ≤ 1) (hm : Measurable ψ) (hψ : ∀ s, ‖ψ s‖ ≤ 1)
    (ho : pairedScores H φ ψ (atStage M H) θ₀ w₀)
    (hc : ∀ g, consistent H (q g) (π g)) (hq : ∀ g, pairedScores H φ ψ (q g) (θ g) (w g))
    (hb : ∀ g h, h < H → ‖θ g h‖ ≤ 3 ∧ ‖w g h‖ ≤ 4) :
    qRank M (Measure.dirac s) H 4 q π :=
  (paired_rank M (Measure.dirac s) H 2 φ ψ q π θ w θ₀ w₀ 3 4 hp hφ hm hψ ho hc hq hb).1

theorem terminal_column (a b : EuclideanSpace ℝ (Fin 1))
    (u v : ℕ → EuclideanSpace ℝ (Fin 1)) :
    ‖featureBlocks (a-b) (valueVector 1 u 1 - valueVector 1 v 1)‖ ≤ ‖a‖ + ‖b‖ := by
  have h := (feature_blocks (a-b) (valueVector 1 u 1 - valueVector 1 v 1) a b).2
  simpa [valueVector] using h.trans
    (add_le_add (norm_sub_le a b) (le_refl _))

end Tests.PairedRankCanary
