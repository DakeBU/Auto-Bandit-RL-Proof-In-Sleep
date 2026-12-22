import BanditRLProof.RL.PredictionMean

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.PredictionMeanCanary

theorem last_prediction (M : Model Unit Unit) (q : ℕ → Unit × Unit → ℝ)
    (π : ℕ → Unit → Unit) (hc : consistent 1 q π) :
    Integrable (predicted 1 q 0) (Measure.dirac ()) := by
  let μ := Measure.dirac ()
  haveI := observation_probability M μ 0 π π hc.1 (hc.1 0)
  have hi : Integrable (Function.uncurry (BanditRLProof.RL.BellmanRank.residual M 1 0 q))
      (observationLaw M μ 0 π π) := by
    exact integrable_const (BanditRLProof.RL.BellmanRank.residual M 1 0 q ((),()) ())
  have hv : Integrable (predicted 1 q (0+1)) (stateLaw M μ π (0+1)) := by simp [predicted]
  have ht := (prediction_mean M μ 1 0 π q Nat.one_pos hc hi hv).1
  rw [stateLaw] at ht
  exact ht

theorem greedy_average (M : Model Unit Unit) (q : ℕ → Unit × Unit → ℝ)
    (π : ℕ → Unit → Unit) (hc : consistent 1 q π)
    (hi : Integrable (q 0) (pairLaw M (Measure.dirac ()) π 0)) :
    (∫ z, q 0 z ∂pairLaw M (Measure.dirac ()) π 0) = q 0 ((),π 0 ()) := by
  rw [← (diagonal_scores M _ hc 0 Nat.one_pos hi).2,stateLaw,integral_dirac,
    predicted_greedy hc 0 Nat.one_pos]

end Tests.PredictionMeanCanary
