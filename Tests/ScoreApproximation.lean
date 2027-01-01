import BanditRLProof.RL.ScoreApproximation

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.ScoreApproximationCanary

theorem terminal_zero (M : Model Unit ℕ) (a : ℕ) :
    scoreFamily M 1 (fun (_ : Unit) _ _ => 0) 0 () (((),a),()) = -M.r 0 ((),a) := by
  simp [scoreFamily,BanditRLProof.RL.BellmanRank.residual,predicted]

theorem infinite_action_rate (M : Model Unit ℕ) :
    uniformRate 1 (scoreFamily M 1 (fun (_ : Unit) _ _ => 0)) (finiteRadius 3 1) := by
  simpa using score_approximation M 1 (fun (_ : Unit) _ _ => 0) (fun _ _ _ => 0)
    (fun _ => ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩)
    (fun _ _ _ _ => by simp)

end Tests.ScoreApproximationCanary
