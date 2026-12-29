import BanditRLProof.RL.BarrierStepCount
import Tests.MismatchProbability
import Tests.UniformBarrierGap
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierStepCountCanary

open BanditRLProof.PolicyGradient Tests.MismatchProbabilityCanary Tests.UniformBarrierGapCanary

theorem unit_threshold_cost :
    2 * (1:ℝ) * (1/(1-0)) / ((1/2)/(2*1*1))^2 =
      8 * 1 * 1^2 * 1^2 / ((1-0)*(1/2)^2) :=
  barrier_stationarity_steps 0 (1/2) 1 1 1 zero_lt_one (by norm_num) zero_lt_one zero_lt_one

theorem split_cost :
    8 * (33:ℝ) * 1^2 * 2^2 / ((1-1/2)*(1/2)^2) ≤
      64*1^2*2^2 / ((1-1/2)^4*(1/2)^2) + 16*1*2^2 / ((1-1/2)*(1/2)) := by
  apply barrier_beta_cost <;> norm_num

theorem envelope_edge :
    8 * (2:ℝ) * 1^2 * 1^2 / ((1-0)*1^2) ≤
      80*1^2*1^2 / ((1-0)^4*1^2) := by
  apply barrier_step_envelope <;> norm_num

theorem missing_upper_bound :
    ¬ 8 * (11:ℝ) * 1^2 * 1^2 / ((1-0)*1^2) ≤
      80*1^2*1^2 / ((1-0)^4*1^2) := by norm_num

end Tests.BarrierStepCountCanary
