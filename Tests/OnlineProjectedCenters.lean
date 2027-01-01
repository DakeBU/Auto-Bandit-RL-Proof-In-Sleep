import BanditRLProof.OnlineProjectedCenters
import Tests.OnlineProjectedSampling
import Tests.OnlineProjectedConversion
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineProjectedCentersCanary

open BanditRL.OnlineTraining Tests.OnlineProjectedSamplingCanary Tests.OnlineProjectedConversionCanary

def values (t : ℕ) : ℝ := (t:ℝ)

theorem empty_uniform : (range 0).centerMass (fun _ => (1:ℝ)) values = 0 := by
  rw [uniform_center]
  simp

theorem empty_weighted : (range 0).centerMass indexWeight values = 0 := by
  rw [weighted_center]
  simp

theorem pair_uniform : (range 2).centerMass (fun _ => (1:ℝ)) values = 1/2 := by
  rw [uniform_center]
  norm_num [values,Finset.sum_range_succ]

theorem pair_index : (range 2).centerMass indexWeight values = 2/3 := by
  rw [weighted_center]
  norm_num [values,Finset.sum_range_succ]

theorem expected_equal (T : ℕ) (ht : 0 < T) :
    projectedGap single zeroSample (fun _ => 1) (fun t => 1 / (1 * ((t:ℝ)+1)))
      0 canonicalPolicy T 0 ≤ 0 := by
  have h := uniform_expected single zeroSample zero_global zero_measure ht 1 (by norm_num)
    one_modulus 0 zero_norm canonicalPolicy (canonicalPolicy_legal single) 0 rfl 0 rfl
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul,zero_div] using h

end Tests.OnlineProjectedCentersCanary
