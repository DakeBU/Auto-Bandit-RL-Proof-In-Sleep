import BanditRLProof.RL.RoundUnion

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.RoundUnionCanary

theorem eight_pairs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (U : ℕ → ℕ → Set Ω)
    (hu : ∀ t < 4, ∀ h < 2, MeasurableSet (U t h) ∧ ENNReal.ofReal (15/16) ≤ P (U t h)) :
    ENNReal.ofReal (1/2) ≤ P {ω | ∀ t < 4, ∀ h < 2, ω ∈ U t h} := by
  have he := round_union P 2 4 (1/2) U (by decide) (by decide) (by norm_num) (by norm_num)
  norm_num at he hu ⊢
  exact (he hu).2

theorem repeated_event {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (A : Set Ω) (hA : MeasurableSet A)
    (hp : ENNReal.ofReal (7/8) ≤ P A) :
    ENNReal.ofReal (1/2) ≤ P A := by
  have he := round_union P 2 2 (1/2) (fun _ _ => A) (by decide) (by decide)
    (by norm_num) (by norm_num)
  norm_num at he
  have ht := (he fun _ _ _ _ => ⟨hA,hp⟩).2
  apply ht.trans
  exact measure_mono fun ω h => h 0 (by decide) 0 (by decide)

end Tests.RoundUnionCanary
