import BanditRLProof.RL.UniformRowKL
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.UniformRowKLCanary

open BanditRLProof.PolicyGradient

def tilt (b : Bool) : ℝ := if b then Real.log 3 else 0

theorem tilt_denom : softmaxDenominator tilt = 4 := by
  norm_num [softmaxDenominator,tilt,Real.exp_log]

theorem tilt_high : softmaxProbability tilt true = 3/4 := by
  rw [softmaxProbability,tilt_denom]
  norm_num [tilt, Real.exp_log (by norm_num : (0:ℝ) < 3)]

theorem tilt_low : softmaxProbability tilt false = 1/4 := by
  rw [softmaxProbability,tilt_denom]
  norm_num [tilt]

theorem oriented :
    uniformRowKL tilt = 1/2 * Real.log ((1/2)/(3/4)) + 1/2 * Real.log ((1/2)/(1/4)) := by
  unfold uniformRowKL
  simp [tilt_high,tilt_low]

theorem tilted_mean :
    uniformRowKL tilt = -Real.log 2 - 1/2*(Real.log (3/4)+Real.log (1/4)) := by
  rw [uniform_row_expand]
  simp [tilt_high,tilt_low]

theorem tilt_nonneg : 0 ≤ uniformRowKL tilt := uniform_row_nonneg tilt

theorem one_action : uniformRowKL (0 : Unit → ℝ) = 0 := uniform_row_zero
theorem tied_pair : uniformRowKL (0 : Bool → ℝ) = 0 := uniform_row_zero

end Tests.UniformRowKLCanary
