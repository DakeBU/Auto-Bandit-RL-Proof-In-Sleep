import BanditRLProof.RL.BarrierTuning
import Tests.MismatchProbability
import Tests.UniformBarrierGap
import Tests.BarrierStepCount
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierTuningCanary

open BanditRLProof.PolicyGradient Tests.MismatchProbabilityCanary Tests.UniformBarrierGapCanary Tests.BarrierStepCountCanary

theorem largest_weight : barrierWeight (1/2) 2 1 = 1/2 := by norm_num [barrierWeight]

theorem scaled_epsilon :
    2 * barrierWeight (1/2) 1 2 / (1-1/2) * 2 = 1 :=
  (tuned_barrier_identity (1/2) 1 2 (by norm_num) zero_lt_one (by norm_num)).2

theorem smaller_weight : barrierWeight (1/2) 1 2 = 1/8 := by norm_num [barrierWeight]

theorem outside_interval : 1 < barrierWeight 0 3 1 := by norm_num [barrierWeight]

theorem singleton_budget :
    2 * (1:ℝ) * (1/(1-0)) / (barrierWeight 0 1 1/(2*1*1))^2 ≤
      320*1^2*1^2/((1-0)^6*1^2)*1^2 := by
  apply barrier_iteration_budget <;> norm_num [barrierWeight]

theorem nontrivial_budget :
    2 * (32:ℝ) * (1/(1-1/2)) / (barrierWeight (1/2) 1 2/(2*2*3))^2 ≤
      320*2^2*3^2/((1-1/2)^6*1^2)*2^2 := by
  apply barrier_iteration_budget <;> norm_num [barrierWeight]

end Tests.BarrierTuningCanary
