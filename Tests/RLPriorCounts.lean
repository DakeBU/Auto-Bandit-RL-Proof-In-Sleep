import BanditRLProof.RL.RLPriorCounts
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLPriorCountsCanary

theorem no_suffix (K : ℕ) (x : ActionTrace (Fin K)) : postSum x K = 0 := by
  simp [postSum]

theorem one_pull :
    postSum (K := 1) (fun _ => 0) 1 <
      ∑ a : Fin 1, ∑ j ∈ range (pullCount (fun _ => (0 : Fin 1)) a 1), countWeight (j+1) :=
  extra_endpoint _ (by decide) le_rfl (fun _ => Subsingleton.elim _ _)

theorem one_repeat : postSum (K := 1) (fun _ => 0) 2 = 1 := by
  norm_num [postSum, countWeight]

end Tests.RLPriorCountsCanary
