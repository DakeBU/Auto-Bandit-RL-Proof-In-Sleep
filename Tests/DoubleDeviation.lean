import BanditRLProof.RL.DoubleDeviation

open MeasureTheory BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.DoubleDeviationCanary

theorem countable_pairs (ν : Measure Bool) [IsProbabilityMeasure ν]
    (D : Fin 2 → Bool) (f : ℕ → ℕ → Bool → ℝ) (hb : ∀ i j z, |f i j z| ≤ 1) :
    deviation ν (f 7 8) D ≤ ⨆ i, ⨆ j, deviation ν (f i j) D :=
  double_deviation ν D f 1 (by decide) zero_le_one
    (fun _ _ => Integrable.of_finite) hb 7 8

theorem repeated_index (ν : Measure Bool) [IsProbabilityMeasure ν]
    (D : Fin 2 → Bool) (f : Bool → Unit → Bool → ℝ) (hb : ∀ i j z, |f i j z| ≤ 3) :
    deviation ν (f true ()) D ≤ ⨆ i, ⨆ j, deviation ν (f i j) D :=
  double_deviation ν D f 3 (by decide) (by norm_num)
    (fun _ _ => Integrable.of_finite) hb true ()

end Tests.DoubleDeviationCanary
