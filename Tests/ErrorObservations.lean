import BanditRLProof.RL.ErrorObservations

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.ErrorObservationsCanary

theorem unswitched {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (π : ℕ → S → A)
    (hp : ∀ i, Measurable (π i)) (h : ℕ) :
    IsProbabilityMeasure (pairLaw M μ π h ⊗ₘ M.P h) :=
  observation_probability M μ h π π hp (hp h)

theorem two_actions (M : Model Unit Bool) :
    IsProbabilityMeasure (observationLaw M (Measure.dirac ()) 0
      (fun _ _ => false) (fun _ _ => true)) :=
  observation_probability M _ 0 _ _ (fun _ => measurable_const) measurable_const

end Tests.ErrorObservationsCanary
