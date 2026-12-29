import BanditRLProof.RL.BudgetedRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.BudgetedRankCanary

theorem shared_unit_budget (H : ℕ) :
    budgeted H 1 1 1 (fun _ (_ _ : Bool) => 0) := by
  exact ⟨le_rfl,le_rfl,fun _ _ => ⟨0,0,by simp [factors]⟩⟩

theorem large_error_excluded :
    ¬ budgeted 1 1 1 1 (fun _ (_ _ : Unit) => 2) := by
  intro hb
  obtain ⟨_,_,hf⟩ := hb.2.2 0 Nat.one_pos
  have h := error_size hf () ()
  norm_num at h

end Tests.BudgetedRankCanary
