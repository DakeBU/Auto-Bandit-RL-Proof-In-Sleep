import BanditRLProof.RL.GreedyMismatch

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.GreedyMismatchCanary

theorem singleton_class :
    ∃ (M : Model Unit Unit) (Q : Unit → ℕ → Unit × Unit → ℝ)
      (a : Unit → ℕ → Unit → Unit),
      (∀ f, ∃ hc : consistent 1 (Q f) (a f), achieves M 1 (a f) hc.1) ∧
      ¬ ∃ f, realizes M 1 (Q f) := by
  obtain ⟨M,q,π,hc,_,ho,hn⟩ := greedy_mismatch
  exact ⟨M,fun _ => q,fun _ => π,fun _ => ⟨hc,ho⟩,fun ⟨_,he⟩ => hn he⟩

theorem positive_gap :
    ∃ (M : Model Unit Unit) (q : ℕ → Unit × Unit → ℝ),
      q 0 ((),()) - atStage M 1 0 ((),()) = 1 := by
  obtain ⟨M,q,_,_,hb,_⟩ := greedy_mismatch
  refine ⟨M,q,?_⟩
  rw [(switch_seed M 1).2.2 0 Nat.one_pos,(hb _).2]
  exact (congrArg (fun x => (1:ℝ)-x) (hb ((),())).1).trans (sub_zero _)

end Tests.GreedyMismatchCanary
