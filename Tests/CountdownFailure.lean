import BanditRLProof.RL.CountdownFailure
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.DiscountedRL.Countdown BanditRLProof.DiscountedRL.FittedControl
open BanditRLProof.FixedRegression (Batch)
open BanditRLProof.DiscountedRL.Pulse BanditRLProof.DiscountedRL.HistoryCoverage
noncomputable section
open BanditRLProof.DiscountedRL.CountdownFailure
namespace Tests.CountdownFailureCanary

theorem slack : 56 < valueLoss (rule 1000) - comparison := by
  rw [top_loss _ (selects _)]
  linarith only [comparison_small]

theorem half : (Measure.pi (fun _ : Fin (10^15) => logging)).real (possible (10^15)) < 1/2 :=
  (failure.2.2.2.2 _ le_rfl).2.2.2

theorem complete_batch :
    ∃ D : Fin 2004 → Pair, ∀ q : ℕ → Pair → ℝ, q 0 = table 0 →
      fits (99/100) family (batch D) q → valueLoss (rule 1000) = 100 ∧
      ∀ f, greedyFor (q 1000) f → valueLoss f = 100 := by
  have he : Fintype.card Pair = 2004 := by simp [Pair,Level]
  let e := (Fintype.equivFinOfCardEq he).symm
  refine ⟨e,?_⟩
  intro q hq h
  rw [unique_path _ e e.surjective q hq h]
  exact ⟨top_loss _ (selects _),top_loss⟩

theorem after_stop : valueLoss (rule 1001) = 0 := by
  have h : rule 1001 = fun _ => true := by
    funext s
    simp [rule]
  rw [valueLoss,h,loss.2.1,optimum.state_best gain_range (by norm_num) (by norm_num),sub_self]
end Tests.CountdownFailureCanary
