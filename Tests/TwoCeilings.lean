import BanditRLProof.RL.TwoCeilings

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl Filter
open scoped ProbabilityTheory Topology RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.TwoCeilingsCanary

theorem before_cutoff :
    rankRounds 1 1 1 1 (if (1:ℝ)/24 < (1/2)/11 then 1 else 2) = 14 := by
  simpa using two_ceilings.2.2.1 11 (by decide)

theorem equality_case :
    rankRounds 1 1 1 1 (if (1:ℝ)/24 < (1/2)/12 then 1 else 2) = 10 := by
  simpa using two_ceilings.2.2.1 12 (by decide)

end Tests.TwoCeilingsCanary
