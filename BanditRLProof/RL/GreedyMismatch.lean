import BanditRLProof.RL.GreedyScores

/-!
Agarwal et al., June 27, 2026. Chapter 8, p. 96. A one-stage, one-action counterexample
to the converse from optimality to exact scores.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem greedy_mismatch :
  ∃ (M : Model Unit Unit) (q : ℕ → Unit × Unit → ℝ) (π : ℕ → Unit → Unit)
    (hc : consistent 1 q π),
    (∀ x, M.r 0 x = 0 ∧ q 0 x = 1) ∧
    achieves M 1 π hc.1 ∧ ¬ realizes M 1 q := by
  let M : Model Unit Unit :=
    { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
      prob := fun _ => inferInstance
      r := fun _ _ => 0
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨le_rfl,zero_le_one⟩ }
  let q := fun (_ : ℕ) (_ : Unit × Unit) => (1:ℝ)
  let π := fun (_ : ℕ) (_ : Unit) => ()
  have hc : consistent 1 q π :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  refine ⟨M,q,π,hc,fun _ => ⟨rfl,rfl⟩,?_,?_⟩
  · exact greedy_dates M 1 Nat.one_pos (fun _ _ => measurable_of_finite _)
      π hc.1 (fun _ _ _ _ => le_rfl)
  · intro he
    have hx := congrFun (he 0 Nat.one_pos) ((),())
    rw [(switch_seed M 1).2.2 0 Nat.one_pos] at hx
    exact one_ne_zero (show (1:ℝ) = 0 from hx)

end BanditRLProof.RL.BellmanRank
