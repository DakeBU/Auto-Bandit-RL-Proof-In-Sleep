import BanditRLProof.RL.MeasurableScores

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.MeasurableScoresCanary

theorem after_horizon (M : Model Unit Unit)
    (φ : Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (T : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hb : boundedBackups M 1 φ 1 T) :
    Measurable (qLoss (fun s a => φ (s,a)) (fun s a => M.r 2 (s,a)) 0 0) :=
  measurable_scores M 1 2 φ 1 T (measurable_of_finite _) hb 0 0

theorem arbitrary_weights (M : Model Unit ℕ)
    (φ : Unit × ℕ → EuclideanSpace ℝ (Fin 2))
    (T : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hb : boundedBackups M 2 φ 0 T) (u v : EuclideanSpace ℝ (Fin 2)) :
    Measurable (qLoss (fun s a => φ (s,a)) (fun s a => M.r 1 (s,a)) u v) :=
  measurable_scores M 2 1 φ 0 T (measurable_of_countable _) hb u v

end Tests.MeasurableScoresCanary
