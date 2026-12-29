import BanditRLProof.RL.CompleteApproximation

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.CompleteApproximationCanary

theorem last_column {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : F → ℕ → EuclideanSpace ℝ (Fin d)) (π : F → ℕ → S → A)
    (hr : 0 ≤ R) (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M 1 φ R T)
    (h0 : ∀ g, w g 1 = 0) (hw : ∀ g, ‖w g 0‖ ≤ R) :
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    (∀ g x, |Q g 0 x| ≤ 1) → (∀ g, consistent 1 (Q g) (π g)) →
    ∀ f g, qError M μ 1 0 (π f) (Q g) =
      ⟪∫ x, φ x ∂pairLaw M μ (π f) 0,w g 0 - T 0 0⟫ := by
  intro Q hq hc f g
  have hf := (complete_approximation M μ 1 d φ R T w π hr hm hb ht h0
    (by simpa using hw) (by simpa [Q] using hq) hc).2.2 0 Nat.one_pos
  simpa only [Nat.zero_add,h0] using hf.2.2.2.2 f g

theorem countable_actions (M : Model Unit ℕ)
    (φ : Unit × ℕ → EuclideanSpace ℝ (Fin 2))
    (T : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (w : ℕ → ℕ → EuclideanSpace ℝ (Fin 2)) (π : ℕ → ℕ → Unit → ℕ)
    (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M 2 φ 1 T)
    (h0 : ∀ g, w g 2 = 0) (hw : ∀ g h, h < 2 → ‖w g h‖ ≤ 1) :
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    (∀ g h, h < 2 → ∀ x, |Q g h x| ≤ (2:ℕ)) → (∀ g, consistent 2 (Q g) (π g)) →
    qRank M (Measure.dirac ()) 2 2 Q π ∧
      uniformRate 2 (scoreFamily M 2 Q) (fun m p => qRadius 2 m 1 2 p) := by
  intro Q hq hc
  have h := complete_approximation M (Measure.dirac ()) 2 2 φ 1 T w π zero_le_one
    (measurable_of_countable _) hb ht h0 hw hq hc
  exact ⟨h.1,h.2.1⟩

end Tests.CompleteApproximationCanary
