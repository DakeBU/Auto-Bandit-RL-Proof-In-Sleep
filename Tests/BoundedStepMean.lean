import BanditRLProof.RL.BoundedStepMean

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.BoundedStepMeanCanary

theorem zero_score (M : Model Unit Unit) (z : Unit × Unit) :
    |stepMean M 1 0 (fun _ _ => 0) z| ≤ 1 := by
  have hc : consistent 1 (fun (_ : ℕ) (_ : Unit × Unit) => 0) (fun _ _ => ()) :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  simpa using bounded_step_mean M 1 0 _ _ 0 Nat.one_pos hc (by simp) z

theorem last_reward (M : Model Unit Unit) (z : Unit × Unit) :
    stepMean M 1 0 (fun _ _ => 0) z = -M.r 0 z := by
  simp [stepMean,BanditRLProof.RL.BellmanRank.residual,predicted]

end Tests.BoundedStepMeanCanary
