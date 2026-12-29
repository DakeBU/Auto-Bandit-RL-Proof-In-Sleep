import BanditRLProof.RL.DeviationTransfer
import Mathlib.Tactic.NormNum

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101. Pointwise absolute boundedness also
bounds every deviation for a positive sample size.
-/

open MeasureTheory BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem deviation_size :
  ∀ {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {m : ℕ} (D : Fin m → Z) (f : Z → ℝ) (B : ℝ),
    0 < m → 0 ≤ B → Integrable f ν → (∀ z, |f z| ≤ B) → deviation ν f D ≤ 2*B := by
  intro Z _ ν _ m D f B hm hb hi hf
  have h := deviation_transfer ν D f (fun _ => 0) B hm hb hi (integrable_const _)
    (by simpa using hf)
  simpa [deviation] using h

end BanditRLProof.RL.BellmanRank
