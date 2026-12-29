import BanditRLProof.RL.FreshBatch
import BanditRLProof.RL.FiniteLoss

/-!
Agarwal et al., June 27, 2026. Lemma 8.14, p. 105. Check measurability for a countable
family of losses with measurable history-dependent target means.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- One joint accuracy event on the history and batch space shared by all tested candidates. -/
def batchEvent {G Y Z : Type*} (m : ℕ) (L : G → Z → ℝ)
    (a : Y → G → ℝ) (b : ℝ) : Set (Y × (Fin m → Z)) :=
  {p | ∀ g, |batchMean (L g) p.2 - a p.1 g| ≤ b}

theorem batch_event :
  ∀ {G Y Z : Type*} [MeasurableSpace Y] [MeasurableSpace Z] [Countable G]
    (m : ℕ) (L : G → Z → ℝ) (a : Y → G → ℝ) (b : ℝ),
    (∀ g, Measurable (L g)) → (∀ g, Measurable (fun y => a y g)) →
    MeasurableSet (batchEvent m L a b) := by
  intro G Y Z _ _ _ m L a b hl ha
  unfold batchEvent
  rw [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro g
  apply measurableSet_le _ measurable_const
  exact (((batch_measurable (hl g) m).comp measurable_snd).sub
    ((ha g).comp measurable_fst)).abs

end BanditRLProof.RL.BellmanRank
