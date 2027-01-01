import BanditRLProof.RL.OccupancyObstruction

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.OccupancyObstructionCanary

theorem scalar_q_fails :
    ¬ qRank zeroStage (Measure.dirac ()) 1 1 (fun g : ℕ => fun _ _ => (g:ℝ))
      (fun _ _ _ => ()) :=
  (occupancy_obstruction.2.2.2.2 1).1

theorem large_v_fails :
    ¬ vRank zeroStage (Measure.dirac ()) 1 100 (fun g : ℕ => fun _ _ => (g:ℝ))
      (fun _ _ _ => ()) :=
  (occupancy_obstruction.2.2.2.2 100).2

end Tests.OccupancyObstructionCanary
