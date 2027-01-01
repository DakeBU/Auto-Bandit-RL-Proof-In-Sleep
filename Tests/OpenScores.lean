import BanditRLProof.RL.OpenScores

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.OpenScoresCanary

theorem no_first_choice :
    ∃ u : ↥(Set.Ico (0:ℝ) 1) → ℝ, ¬ ∃ g, ∀ j, u j ≤ u g := by
  obtain ⟨_,q,_,_,hn⟩ := open_scores
  refine ⟨fun j => predicted 1 (q j) 0 (),?_⟩
  rintro ⟨g,hg⟩
  apply hn 0 (fun _ _ _ => 0)
  exact ⟨g,by simp [survivors],fun j _ => hg j⟩

theorem feasible_start :
    ∃ (M : Model Unit Unit) (q : ↥(Set.Ico (0:ℝ) 1) → ℕ → Unit × Unit → ℝ)
      (z : ↥(Set.Ico (0:ℝ) 1)),
      realizes M 1 (q z) ∧ z ∈ survivors 1 0 (fun _ _ _ => 0) 0 ∧
      ¬ ∃ g, optimistic 1 0 (fun j => predicted 1 (q j) 0 ()) (fun _ _ _ => 0) 0 g := by
  obtain ⟨M,q,_,⟨z,hz⟩,hn⟩ := open_scores
  exact ⟨M,q,z,hz,by simp [survivors],hn _ _⟩

end Tests.OpenScoresCanary
