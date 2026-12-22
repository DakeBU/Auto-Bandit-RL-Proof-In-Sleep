import BanditRLProof.RL.UniformBatches
import BanditRLProof.RL.ScoreApproximation
import BanditRLProof.RL.WeightedApproximation
import BanditRLProof.RL.OptimisticValue
import BanditRLProof.RL.ErrorEstimates

/-!
Agarwal et al., June 27, 2026. Algorithm 8, pp. 99 and 104. Identify the population
means for the Q batch and the finite-action importance-weighted V batch.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem sampling_modes :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (s : S) (H : ℕ) (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A),
    (∀ g, consistent H (q g) (π g)) →
    populationMeans H (scoreFamily M H q)
      (fun h f => observationLaw M (Measure.dirac s) h (π f) (π f))
      (modeError false M s H q π) ∧
    ∀ [MeasurableSingletonClass A] [Fintype A],
    populationMeans H (weightedFamily M H q π)
      (fun h f => explorationLaw M (Measure.dirac s) h (π f))
      (modeError true M s H q π) := by
  intro G S A _ _ _ M s H q π hc
  constructor
  · intro h hh
    refine ⟨fun g => residual_measurable M h hh (hc g),?_⟩
    intro i
    refine ⟨observation_probability M _ h (π i) (π i) (hc i).1 ((hc i).1 h),?_⟩
    intro g hi
    exact (sample_errors M _ H h hh (π i) (π g) (q g) (hc i).1 (hc g)).2.2.2 hi
  · intro _ _ h hh
    refine ⟨fun g => (importance_formula M H h hh (π g) (q g) (hc g)).1,?_⟩
    intro i
    refine ⟨(exploration_measure M _ h (π i) (π i) (hc i).1 ((hc i).1 h)).1,?_⟩
    intro g hi
    exact (value_mean M _ H h hh (π i) (π g) (q g) (hc i).1 (hc g)).2 hi

end BanditRLProof.RL.BellmanRank
