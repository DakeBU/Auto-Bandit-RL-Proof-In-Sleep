import BanditRLProof.RL.FreshProjection

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.FreshProjectionCanary

theorem repeated_output {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Y)
    (D : Ω → Fin 3 → Bool) (ν : Y → Measure Bool) (hp : ∀ y, IsProbabilityMeasure (ν y))
    (hf : freshBatch P past D ν) :
    freshBatch P past (fun ω i => (D ω i,D ω i)) (fun y => (ν y).map (fun z => (z,z))) :=
  fresh_projection P past D ν (fun z => (z,z)) hp hf (measurable_id.prodMk measurable_id)

theorem no_observations {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : Ω → Fin 0 → Unit × Bool)
    (ν : Unit → Measure (Unit × Bool)) (hp : ∀ y, IsProbabilityMeasure (ν y))
    (hf : freshBatch P (fun _ => ()) D ν) :
    freshBatch P (fun _ => ()) (fun ω i => (D ω i).2) (fun y => (ν y).map Prod.snd) :=
  fresh_projection P _ D ν _ hp hf measurable_snd

end Tests.FreshProjectionCanary
