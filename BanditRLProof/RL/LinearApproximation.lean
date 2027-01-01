import BanditRLProof.RL.LinearEvent
import BanditRLProof.RL.PullEvent
import BanditRLProof.RL.MeasurableScores
import BanditRLProof.RL.BackupWeights
import BanditRLProof.RL.ScoreApproximation

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101. Apply the corrected Q estimate on
the actual observation triples and use zero as the last weight.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem linear_approximation :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (H d : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : F → ℕ → EuclideanSpace ℝ (Fin d)),
    0 ≤ R → Measurable φ → (∀ x, ‖φ x‖ ≤ 1) → boundedBackups M H φ R T →
    (∀ g, w g H = 0) → (∀ g h, h < H → ‖w g h‖ ≤ R) →
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    (∀ g h, h < H → ∀ x, |Q g h x| ≤ (H:ℝ)) →
    uniformRate H (scoreFamily M H Q) (fun m p => qRadius d m R H p) := by
  intro S A F _ _ _ M H d φ R T w hr hm hb ht h0 hw Q hq m p hmp hp hp' h hh ν hν
  let f := fun z : (S × A) × S => (z.1.1,z.1.2,z.2)
  have hf : Measurable f :=
    (measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  haveI : IsProbabilityMeasure (ν.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (Nat.zero_le h).trans_lt hh
  let ψ := fun s a => φ (s,a)
  let r := fun s a => M.r h (s,a)
  have hw' (g i) (hi : i ≤ H) : w g i ∈ weights ψ R H := by
    rcases eq_or_lt_of_le hi with he|hl
    · rw [he,h0 g]
      refine ⟨by simpa using hr,?_⟩
      intro s a
      simp
    · exact ⟨hw g i hl,fun s a => hq g i hl (s,a)⟩
  have he := linear_event ψ r (ν.map f) R H p m (fun g => w g h) (fun g => w g (h+1))
    hr hH hp hp' hmp (fun s a => hb (s,a)) (fun s a => M.bounds h (s,a))
    (fun u _ v _ => measurable_scores M H h φ R T hm ht u v)
    (fun g => hw' g h hh.le) (fun g => hw' g (h+1) hh)
  have eq : scoreFamily M H Q h =
      fun g z => qLoss ψ r (w g h) (w g (h+1)) (f z) := by
    funext g z
    change residual M H h (Q g) z.1 z.2 = _
    unfold residual
    rw [show predicted H (Q g) (h+1) =
      envelope (table (fun y => (φ y).ofLp) (w g (h+1)).ofLp) from
      terminal_envelope φ H (w g) (h0 g) (h+1) hh]
    rfl
  rw [eq]
  exact pull_event ν f _ m p _ hf he

end BanditRLProof.RL.BellmanRank
