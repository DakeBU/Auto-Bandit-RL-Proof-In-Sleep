import BanditRLProof.RL.RoundObstruction

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl Filter
open scoped ProbabilityTheory Topology RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.RoundObstructionCanary

theorem admissible_q :
    uniformRate 1 (scoreFamily zeroStage 1 (fun (_ : Unit) _ _ => 0)) (jumpRate 8) :=
  (round_obstruction 8 (by norm_num)).2.2.2.2.2.1

theorem admissible_v :
    uniformRate 1 (weightedFamily zeroStage 1 (fun (_ : Unit) _ _ => 0)
      (fun _ _ _ => ())) (jumpRate 8) :=
  (round_obstruction 8 (by norm_num)).2.2.2.2.2.2.1

end Tests.RoundObstructionCanary
