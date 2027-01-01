import BanditRLProof.RL.RowTilt
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.RowTiltCanary

open BanditRLProof.PolicyGradient

theorem one_point (z Q : Unit → ℝ) (c : ℝ) :
    0 < rowPartition z Q c := row_partition_positive _ _ _

theorem zero_signal (z : Bool → ℝ) (c : ℝ) : rowPartition z 0 c = 1 := by
  simpa [rowPartition] using softmaxProbability_sum z

theorem zero_rate (z Q : Bool → ℝ) : rowPartition z Q 0 = 1 := by
  simpa [rowPartition] using softmaxProbability_sum z

theorem common_translation (z : Bool → ℝ) (t : ℝ) (a : Bool) :
    softmaxProbability (fun b => z b + t) a = softmaxProbability z a := by
  have q := probability_tilt z 0 0 t a
  rw [zero_rate] at q
  simpa using q

theorem negative_shift (z Q : Bool → ℝ) (a : Bool) :
    softmaxProbability (fun b => z b + (-2) * Q b + (-5)) a =
      softmaxProbability z a * Real.exp ((-2) * Q a) / rowPartition z Q (-2) :=
  probability_tilt z Q _ _ _

theorem denominator_check (c : ℝ) :
    softmaxDenominator (fun _ : Bool => c) =
      softmaxDenominator (0 : Bool → ℝ) * Real.exp c := by
  have q := partition_as_ratio (0 : Bool → ℝ) 0 0 c
  rw [zero_rate] at q
  simpa using q

end Tests.RowTiltCanary
