import BanditRLProof.RL.FeasibleChoices

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.FeasibleChoicesCanary

theorem one_candidate (u : Unit → ℝ) (e : ℕ → ℕ → Unit → ℝ) (T : ℕ) :
    followsChoices 1 T 1 u e (fun _ => ()) := by
  rintro t _ ⟨g,hg⟩
  exact ⟨hg,fun _ _ => le_rfl⟩

theorem opening_choice (e : ℕ → ℕ → Bool → ℝ) (f : ℕ → Bool)
    (hc : followsChoices 2 3 1 (fun g => if g then 1 else 0) e f) : f 0 = true := by
  have hs : true ∈ survivors 2 (Real.sqrt 3 * 1) e 0 := by
    intro h _
    rw [Finset.sum_range_zero]
    exact sq_nonneg _
  have h := (hc 0 (by decide) ⟨true,hs⟩).2 true hs
  cases hf : f 0 with
  | true => rfl
  | false => norm_num [hf] at h

end Tests.FeasibleChoicesCanary
