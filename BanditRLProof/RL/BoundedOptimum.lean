import BanditRLProof.RL.CompleteOperator
import BanditRLProof.RL.GreedyScores

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
Bounded realization of each optimal stage table from the all-weight
backup identity.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem bounded_optimum :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    0 ≤ W → boundedBackups M H φ W T →
    ∀ h ≤ H, ∃ w : EuclideanSpace ℝ (Fin d), ‖w‖ ≤ W ∧
      table (fun y => (φ y).ofLp) w.ofLp = atStage M H h ∧
      ∀ x, atStage M H h x ∈ Set.Icc 0 ((H-h:ℕ):ℝ) := by
  intro S A _ _ _ d M H φ W T hw hb h hh
  induction hh using Nat.decreasingInduction with
  | self =>
    refine ⟨0,by simpa using hw,?_,?_⟩
    · funext x
      rw [(switch_seed M H).1]
      simp [table]
    · intro x
      rw [(switch_seed M H).1]
      simp
  | of_succ h hh ih =>
    obtain ⟨w,hw',hq,hr⟩ := ih
    obtain ⟨he,hn⟩ := hb.2 h hh w
    refine ⟨T h w,hn hw',?_,?_⟩
    · funext x
      rw [table_inner,he,hq,(switch_seed M H).2.1 h hh x]
    · intro x
      have hm := (hb.1 w).1
      rw [hq] at hm
      have hi := (finite_mean hm (fun s => (envelope_bounds hr s).1) (M.P h x)).2
      rw [(switch_seed M H).2.1 h hh x]
      refine ⟨add_nonneg (M.bounds h x).1 hi.1,(add_le_add (M.bounds h x).2 hi.2).trans_eq ?_⟩
      rw [show H-h = H-(h+1)+1 by omega,Nat.cast_add,Nat.cast_one,add_comm]

end BanditRLProof.RL.BellmanRank
