import BanditRLProof.RL.DiagonalLaw

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.DiagonalLawCanary

theorem first_state {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)) (s : S) :
    (observationLaw M (Measure.dirac s) 0 π π).map (fun z => z.1.1) = Measure.dirac s := by
  rw [(diagonal_law M _ π hp 0).2.2,stateLaw]

theorem first_step {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)) (s : S) :
    (observationLaw M (Measure.dirac s) 0 π π).map Prod.snd = M.P 0 (s,π 0 s) := by
  rw [(diagonal_law M _ π hp 0).2.1,stateLaw,stateLaw,
    Measure.map_dirac' (f := fun s => (s,π 0 s)) (measurable_id.prodMk (hp 0)) s]
  exact Measure.dirac_bind (M.P 0).measurable (s,π 0 s)

end Tests.DiagonalLawCanary
