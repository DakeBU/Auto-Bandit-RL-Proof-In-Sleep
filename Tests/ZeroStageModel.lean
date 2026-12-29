import BanditRLProof.RL.ZeroStageModel

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl Filter
open scoped ProbabilityTheory Topology RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ZeroStageModelCanary

theorem both_losses (z : (Unit × Unit) × Unit) :
    scoreFamily zeroStage 1 (fun (_ : Unit) _ _ => 0) 0 () z = 0 ∧
    weightedFamily zeroStage 1 (fun (_ : Unit) _ _ => 0) (fun _ _ _ => ()) 0 () z = 0 :=
  zero_stage_model.2.2.2.1 0 Nat.one_pos () z

theorem empty_history :
    optimistic 1 0 (fun (_ : Unit) => 0) (fun _ _ _ => 3) 0 () := by
  refine ⟨?_,fun _ _ => le_rfl⟩
  intro h _
  simp

end Tests.ZeroStageModelCanary
