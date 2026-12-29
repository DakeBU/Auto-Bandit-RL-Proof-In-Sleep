import BanditRLProof.RL.ExplorationMeasure

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.ExplorationMeasureCanary

theorem two_selectors (M : Model Unit Bool) (b : Bool) :
    let π := fun (_ : ℕ) (_ : Unit) => false
    let ρ := fun (_ : ℕ) (_ : Unit) => b
    (explorationLaw M (Measure.dirac ()) 0 π).withDensity (propensityWeight 0 ρ) =
      observationLaw M (Measure.dirac ()) 0 π ρ := by
  intro π ρ
  exact (exploration_measure M _ 0 π ρ (fun _ => measurable_const) measurable_const).2.2.2

theorem different_successors (h : ℕ) (ρ : ℕ → ℕ → Bool) (s : ℕ) (a : Bool) :
    propensityWeight h ρ ((s,a),s+1) = propensityWeight h ρ ((s,a),s) := rfl

end Tests.ExplorationMeasureCanary
