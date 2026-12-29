import BanditRLProof.RL.CompleteOperator

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.CompleteOperatorCanary

theorem linear_reward {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M H φ R T) (h : ℕ) (hh : h < H) :
    ∃ u : EuclideanSpace ℝ (Fin d), ∀ x, table (fun y => (φ y).ofLp) u.ofLp x = M.r h x :=
  ⟨T h 0,fun x => (table_inner φ _ x).trans ((complete_operator M H φ R T hb ht).2.2 h hh x)⟩

theorem radius_zero {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d))
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M H φ 0 T)
    (h : ℕ) (hh : h < H) (x : S × A) : M.r h x = 0 := by
  have hz := norm_le_zero_iff.mp ((ht.2 h hh 0).2 (by simp))
  rw [← (complete_operator M H φ 0 T hb ht).2.2 h hh x,hz,inner_zero_left]

end Tests.CompleteOperatorCanary
