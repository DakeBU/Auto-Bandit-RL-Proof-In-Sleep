import BanditRLProof.RL.DeviationSize

open MeasureTheory BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.DeviationSizeCanary

theorem one_observation (ν : Measure Bool) [IsProbabilityMeasure ν]
    (f : Bool → ℝ) (hb : ∀ z, |f z| ≤ 2) (D : Fin 1 → Bool) :
    deviation ν f D ≤ 4 := by
  have h := deviation_size ν D f 2 Nat.one_pos (by norm_num) Integrable.of_finite hb
  norm_num at h
  exact h

theorem zero_loss (ν : Measure Unit) [IsProbabilityMeasure ν] (D : Fin 2 → Unit) :
    deviation ν (fun _ => 0) D ≤ 0 := by
  simpa using deviation_size ν D (fun _ => 0) 0 (by decide) le_rfl
    (integrable_const _) (by simp)

end Tests.DeviationSizeCanary
