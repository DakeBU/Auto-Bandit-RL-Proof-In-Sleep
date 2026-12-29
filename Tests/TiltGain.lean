import BanditRLProof.RL.TiltGain
import Tests.ActionKL
import Tests.InitialActionKL
import Tests.TiltComparison
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.TiltGainCanary

open BanditRLProof.PolicyGradient Tests.ActionKLCanary Tests.InitialActionKLCanary Tests.TiltComparisonCanary

theorem zero_signal (z : Bool → ℝ) (c : ℝ) : 1 ≤ rowPartition z 0 c :=
  centered_partition_ge_one z 0 c (by simp)

theorem binary_signal (c : ℝ) :
    1 ≤ rowPartition 0 (fun a : Bool => if a then 1 else -1) c :=
  centered_partition_ge_one _ _ _ (by
    norm_num [Fintype.sum_bool, softmaxProbability, softmaxDenominator])

theorem zero_gain (z Q : Bool → ℝ) :
    actionKL (softmaxProbability (fun a => z a + 0 * Q a + 3)) z +
      Real.log (rowPartition z Q 0) = 0 := by
  rw [← tilt_gain_exact _ _ _ _ (probability_tilt z Q 0 3), zero_mul]

theorem signed_gain (z Q : Bool → ℝ) :
    -1 * (∑ a, softmaxProbability (fun b => z b + -1 * Q b + 2) a * Q a) =
      actionKL (softmaxProbability (fun b => z b + -1 * Q b + 2)) z +
        Real.log (rowPartition z Q (-1)) :=
  tilt_gain_exact _ _ _ _ (probability_tilt z Q (-1) 2)

theorem opposite_bound (z Q : Bool → ℝ)
    (h : ∑ a, softmaxProbability z a * Q a = 0) :
    (∑ a, softmaxProbability (fun b => z b + -1 * Q b + 0) a * Q a) ≤ 0 := by
  obtain ⟨h₁,h₂⟩ := tilt_gain_sandwich _ _ _ _ (probability_tilt z Q (-1) 0) h
  linarith

theorem positive_bound (z Q : Bool → ℝ)
    (h : ∑ a, softmaxProbability z a * Q a = 0) :
    0 ≤ ∑ a, softmaxProbability (fun b => z b + 2 * Q b + 1) a * Q a := by
  obtain ⟨h₁,h₂⟩ := tilt_gain_sandwich _ _ _ _ (probability_tilt z Q 2 1) h
  linarith

end Tests.TiltGainCanary
