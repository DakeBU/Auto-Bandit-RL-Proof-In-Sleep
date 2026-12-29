import BanditRLProof.RL.BackupWeights

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.BackupWeightsCanary

theorem last_envelope {S A : Type*} [Nonempty A] {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (w : ℕ → EuclideanSpace ℝ (Fin d))
    (H : ℕ) (hz : w H = 0) :
    envelope (table (fun y => (φ y).ofLp) (w H).ofLp) = fun _ => 0 := by
  rw [← terminal_envelope φ H w hz H le_rfl,predicted,if_neg (lt_irrefl _)]

theorem one_step {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    {d : ℕ} (M : Model S A) (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d))
    (hr : 0 ≤ R) (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M 1 φ R T)
    (hz : w 1 = 0) (hw : ‖w 0‖ ≤ R) :
    ‖w 0 - T 0 0‖ ≤ 2*R := by
  simpa [hz] using
    (backup_weights M 1 φ R T w hr hb ht hz (by simpa using hw) 0 Nat.one_pos).1

end Tests.BackupWeightsCanary
