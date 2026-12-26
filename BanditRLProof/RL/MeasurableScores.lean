import BanditRLProof.RL.CompleteOperator
import BanditRLProof.RL.FeatureMeans
import BanditRLProof.RL.QFailure

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101. Measurability of features and the
supplied envelopes gives measurability of the unweighted linear losses.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem measurable_scores :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (M : Model S A) (H h : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    Measurable φ → boundedBackups M H φ W T →
    ∀ u v, Measurable (qLoss (fun s a => φ (s,a)) (fun s a => M.r h (s,a)) u v) := by
  intro S A _ _ d M H h φ W T hm ht u v
  have hq : Measurable (table (fun y => (φ y).ofLp) u.ofLp) := by
    simp_rw [funext (table_inner φ u)]
    exact measurable_const.inner hm
  have he := (ht.1 v).1
  have hp : Measurable (fun z : S × A × S => (z.1,z.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  exact ((hq.sub (M.meas h)).comp hp).sub (he.comp (measurable_snd.comp measurable_snd))

end BanditRLProof.RL.BellmanRank
