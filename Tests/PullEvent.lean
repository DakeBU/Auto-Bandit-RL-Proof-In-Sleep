import BanditRLProof.RL.PullEvent

open MeasureTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.PullEventCanary

theorem erase_first (ν : Measure (Unit × Bool)) [IsProbabilityMeasure ν]
    (L : ℕ → Bool → ℝ) (m : ℕ) (p b : ℝ)
    (h : uniformEvent (ν.map Prod.snd) L m p b) :
    uniformEvent ν (fun g z => L g z.2) m p b :=
  pull_event ν Prod.snd L m p b measurable_snd h

theorem empty_sample (ν : Measure Bool) [IsProbabilityMeasure ν]
    (L : Unit → Bool → ℝ) (p b : ℝ) (h : uniformEvent ν L 0 p b) :
    uniformEvent ν (fun g z => L g z) 0 p b := by
  apply pull_event ν id L 0 p b measurable_id
  rwa [Measure.map_id]

end Tests.PullEventCanary
