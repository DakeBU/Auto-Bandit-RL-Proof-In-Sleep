import BanditRLProof.RL.SharedObservations

open MeasureTheory ProbabilityTheory Preorder BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.SharedObservationsCanary

theorem second_stage {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Bool) (M : Model Unit Bool)
    (D : Ω → Fin 3 → Fin 2 → (Unit × Bool) × Unit)
    (hf : freshBatch P past D (fun y => episodeLaw M (Measure.dirac ()) 2
      (fun _ _ => y) (fun _ => measurable_const))) :
    freshBatch P past (fun ω i => D ω i 1) (fun y =>
      observationLaw M (Measure.dirac ()) 1 (fun _ _ => y) (fun _ _ => y)) :=
  shared_observations M (Measure.dirac ()) (by decide : 0 < 2) P past D
    (fun y _ _ => y) (fun _ _ => measurable_const) hf 1 (by decide)

theorem outside_horizon (D : Unit → Fin 2 → Fin 3 → ℕ) (i : Fin 2) :
    readBatch (by decide) D 3 () i = D () i 0 := by
  rfl

end Tests.SharedObservationsCanary
