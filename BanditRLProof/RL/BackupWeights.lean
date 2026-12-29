import BanditRLProof.RL.CompleteOperator
import BanditRLProof.RL.AverageResidual

/-!
Agarwal et al., June 27, 2026. Proposition 8.4, p. 98. Compute the weight representing
the residual after averaging the successor, including the terminal step.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem terminal_envelope {S A : Type*} [Nonempty A] {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (H : ℕ)
    (w : ℕ → EuclideanSpace ℝ (Fin d)) (h0 : w H = 0) (i : ℕ) (hi : i ≤ H) :
    predicted H (fun j => table (fun y => (φ y).ofLp) (w j).ofLp) i =
      envelope (table (fun y => (φ y).ofLp) (w i).ofLp) := by
  rcases eq_or_lt_of_le hi with rfl|hl
  · rw [predicted,if_neg (lt_irrefl _),h0,zero_table]
  · rw [predicted,if_pos hl]

theorem backup_weights :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : ℕ → EuclideanSpace ℝ (Fin d)),
    0 ≤ R → (∀ x, ‖φ x‖ ≤ 1) → boundedBackups M H φ R T →
    w H = 0 → (∀ h < H, ‖w h‖ ≤ R) →
    let q := fun h => table (fun y => (φ y).ofLp) (w h).ofLp
    ∀ h < H, ‖w h - T h (w (h+1))‖ ≤ 2*R ∧
      ∀ x, stepMean M H h q x = ⟪w h - T h (w (h+1)),φ x⟫ := by
  intro S A _ _ _ d M H φ R T w hr hb ht h0 hw q h hh
  have hu : ‖w (h+1)‖ ≤ R := by
    rcases eq_or_lt_of_le (show h+1 ≤ H from hh) with he|hl
    · rwa [he,h0,norm_zero]
    · exact hw _ hl
  obtain ⟨he,hbnd⟩ := ht.2 h hh (w (h+1))
  refine ⟨?_,?_⟩
  · rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hw h hh) (hbnd hu))
  · intro x
    have hi := (complete_operator M H φ R T hb ht).2.1 (w (h+1)) (M.P h x) inferInstance
    have hp : predicted H q (h+1) =
        envelope (table (fun y => (φ y).ofLp) (w (h+1)).ofLp) :=
      terminal_envelope φ H w h0 _ hh
    simp only [stepMean,residual,hp]
    rw [integral_sub (integrable_const (q h x - M.r h x)) hi,integral_const,
      probReal_univ,one_smul,inner_sub_left,he,← sub_sub]
    rw [show q h x = ⟪w h,φ x⟫ from table_inner φ (w h) x]

end BanditRLProof.RL.BellmanRank
