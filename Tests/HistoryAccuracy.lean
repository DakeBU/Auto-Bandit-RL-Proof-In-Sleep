import BanditRLProof.RL.HistoryAccuracy

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.HistoryAccuracyCanary

theorem certain_event (P : Measure Bool) [IsProbabilityMeasure P]
    (D : Bool → Fin 2 → Bool) (ν : Bool → Measure Bool)
    (hf : freshBatch P id D ν) (L : Unit → Bool → ℝ) (a : Bool → Unit → ℝ)
    (hu : ∀ y, uniformEvent (ν y) L 2 0 0)
    (he : ∀ y g, (∫ z, L g z ∂ν y) = a y g) :
    1 ≤ P {ω | ∀ g, |batchMean (L g) (D ω) - a ω g| ≤ 0} := by
  have h := history_accuracy 2 P id D ν L a 0 0 hf hu he
    (batch_event _ _ _ _ (fun _ => measurable_of_countable _)
      (fun _ => measurable_of_countable _))
  simpa using h.2

theorem empty_candidates (b : ℝ) (L : Empty → Bool → ℝ) (a : Bool → Empty → ℝ) :
    batchEvent 2 L a b = Set.univ := by
  ext
  simp [batchEvent]

end Tests.HistoryAccuracyCanary
