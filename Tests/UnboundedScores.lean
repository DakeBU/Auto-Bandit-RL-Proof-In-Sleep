import BanditRLProof.RL.UnboundedScores

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.UnboundedScoresCanary

theorem realized_zero :
    realizes zeroStage 1 (fun _ _ => 0) := by
  simpa using unbounded_scores.2.1

theorem two_modes :
    qError zeroStage (Measure.dirac ()) 1 0 (fun _ _ => ()) (fun _ _ => 19) = 19 ∧
    vError zeroStage (Measure.dirac ()) 1 0 (fun _ _ => ()) (fun _ _ => ())
      (fun _ _ => 19) = 19 := by
  simpa using unbounded_scores.2.2.2 0 19

end Tests.UnboundedScoresCanary
