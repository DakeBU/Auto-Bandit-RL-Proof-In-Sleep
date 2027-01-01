import BanditRLProof.RL.NoiseDiagonal

open MeasureTheory ProbabilityTheory Set Metric Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformNoise

namespace Tests.NoiseDiagonalCanary

theorem center_null :
    spike 0 =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
  spike_null 0

theorem endpoint_hits :
    spike (BoundedContinuousFunction.const Unit (1/16)) 1 = 1 := by
  apply if_pos
  change (1 : ℝ) = 16 * (1/16)
  norm_num

end Tests.NoiseDiagonalCanary
