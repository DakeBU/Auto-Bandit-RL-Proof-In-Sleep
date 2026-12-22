import BanditRLProof.RL.OptimisticSelection
import BanditRLProof.RL.GreedyScores

/-!
Agarwal et al., June 27, 2026. Algorithm 8, p. 99. Even a realizable bounded class may
fail to attain the initial maximum. Use one date and one action.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem open_scores :
  ∃ (M : Model Unit Unit) (q : ↥(Set.Ico (0:ℝ) 1) → ℕ → Unit × Unit → ℝ),
    (∀ g, consistent 1 (q g) (fun _ _ => ()) ∧ ∀ x, |q g 0 x| ≤ 1) ∧
    (∃ z, realizes M 1 (q z)) ∧
    ∀ (R : ℝ) (e : ℕ → ℕ → ↥(Set.Ico (0:ℝ) 1) → ℝ),
      ¬ ∃ g, optimistic 1 R (fun j => predicted 1 (q j) 0 ()) e 0 g := by
  let M : Model Unit Unit :=
    { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
      prob := fun _ => inferInstance
      r := fun _ _ => 0
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨le_rfl,zero_le_one⟩ }
  let q := fun (g : ↥(Set.Ico (0:ℝ) 1)) (_ : ℕ) (_ : Unit × Unit) => g.val
  have hc (g) : consistent 1 (q g) (fun _ _ => ()) :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  refine ⟨M,q,fun g => ⟨hc g,fun _ => ?_⟩,?_,?_⟩
  · exact (abs_of_nonneg g.property.1).trans_le g.property.2.le
  · refine ⟨⟨0,le_rfl,zero_lt_one⟩,?_⟩
    intro h hh
    have he : h = 0 := by omega
    subst h
    exact ((switch_seed M 1).2.2 0 Nat.one_pos).symm
  · rintro R e ⟨g,_,hg⟩
    obtain ⟨a,ha,hb⟩ := exists_between g.property.2
    let j : ↥(Set.Ico (0:ℝ) 1) := ⟨a,g.property.1.trans ha.le,hb⟩
    have hj : j ∈ survivors 1 R e 0 := by
      rw [(prefix_sets 1 R e).1]
      exact Set.mem_univ _
    have ht : predicted 1 (q j) 0 () ≤ predicted 1 (q g) 0 () := hg j hj
    rw [predicted_greedy (hc j) 0 Nat.one_pos,predicted_greedy (hc g) 0 Nat.one_pos] at ht
    exact (not_le.mpr ha) ht

end BanditRLProof.RL.BellmanRank
