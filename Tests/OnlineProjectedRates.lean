import BanditRLProof.OnlineProjectedRates
import Tests.OnlineProjectedSampling
import Tests.OnlineProjectedConversion
import Tests.OnlineProjectedCenters
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineProjectedRatesCanary

open BanditRL.OnlineTraining Tests.OnlineProjectedSamplingCanary Tests.OnlineProjectedConversionCanary Tests.OnlineProjectedCentersCanary

theorem expected_linear (T : ℕ) (ht : 0 < T) :
    projectedGap single zeroSample indexWeight (fun t => 2 / (1 * ((t:ℝ)+1) * ((t:ℝ)+2)))
      0 canonicalPolicy T 0 ≤ 0 := by
  have h := linear_expected single zeroSample zero_global zero_measure ht 1 (by norm_num)
    one_modulus 0 zero_norm canonicalPolicy (canonicalPolicy_legal single) 0 rfl 0 rfl
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div] using h

theorem simultaneous (T : ℕ) (ht : 0 < T) :
    projectedGap single zeroSample (fun _ => 1) (fun t => 1 / (1 * ((t:ℝ)+1)))
        0 canonicalPolicy T 0 ≤ 0 ∧
    projectedGap single zeroSample indexWeight (fun t => 2 / (1 * ((t:ℝ)+1) * ((t:ℝ)+2)))
        0 canonicalPolicy T 0 ≤ 0 := by
  have h := projected_rates single zeroSample zero_global zero_measure ht 1 (by norm_num)
    one_modulus 0 zero_norm 0 rfl 0 rfl
  simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_div] using h

end Tests.OnlineProjectedRatesCanary
