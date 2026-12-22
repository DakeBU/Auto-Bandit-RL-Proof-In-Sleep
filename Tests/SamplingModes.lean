import BanditRLProof.RL.SamplingModes

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.SamplingModesCanary

theorem general_actions {A : Type*} [MeasurableSpace A] [Nonempty A]
    (M : Model Unit A) (π : Unit → ℕ → Unit → A) (q : Unit → ℕ → Unit × A → ℝ)
    (hc : ∀ g, consistent 1 (q g) (π g)) :
    IsProbabilityMeasure (observationLaw M (Measure.dirac ()) 0 (π ()) (π ())) :=
  (((sampling_modes M () 1 q π hc).1 0 Nat.one_pos).2 ()).1

theorem explored_mean (M : Model Unit Bool) (π : Unit → ℕ → Unit → Bool)
    (q : Unit → ℕ → Unit × Bool → ℝ)
    (hc : ∀ g, consistent 1 (q g) (π g))
    (hi : Integrable (weightedFamily M 1 q π 0 ())
      (explorationLaw M (Measure.dirac ()) 0 (π ()))) :
    (∫ z, weightedFamily M 1 q π 0 () z ∂explorationLaw M (Measure.dirac ()) 0 (π ())) =
      vError M (Measure.dirac ()) 1 0 (π ()) (π ()) (q ()) :=
  (((sampling_modes M () 1 q π hc).2 0 Nat.one_pos).2 ()).2 () hi

end Tests.SamplingModesCanary
