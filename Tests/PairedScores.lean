import BanditRLProof.RL.PairedScores

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.PairedScoresCanary

theorem terminal_raw (w : ℕ → EuclideanSpace ℝ (Fin 3)) :
    valueVector 2 w 1 = w 1 ∧ valueVector 2 w 2 = 0 := by
  simp [valueVector]

theorem empty_horizon (M : Model Unit Unit) (φ : Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (ψ : Unit → EuclideanSpace ℝ (Fin 1)) (q : ℕ → Unit × Unit → ℝ)
    (w : ℕ → EuclideanSpace ℝ (Fin 1)) :
    predicted 0 q 0 () = 0 ∧ envelope (atStage M 0 0) () = 0 := by
  have h := paired_scores M 0 φ ψ q w w w w (by simp [pairedScores]) (by simp [pairedScores])
    0 le_rfl ()
  simpa [valueVector] using h

end Tests.PairedScoresCanary
