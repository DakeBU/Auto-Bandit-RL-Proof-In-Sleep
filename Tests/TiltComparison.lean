import BanditRLProof.RL.TiltComparison
import Tests.ActionKL
import Tests.InitialActionKL
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.TiltComparisonCanary

open BanditRLProof.PolicyGradient Tests.ActionKLCanary Tests.InitialActionKLCanary

theorem negative_rate_ratio (z Q : Bool → ℝ) :
    Real.log (softmaxProbability (fun a => z a + -2 * Q a + 7) true /
      softmaxProbability z true) = -2 * Q true - Real.log (rowPartition z Q (-2)) :=
  tilt_log_ratio _ _ _ _ (probability_tilt z Q (-2) 7) _

theorem one_ratio (z Q : Unit → ℝ) (c : ℝ) :
    Real.log (softmaxProbability (fun a => z a + c * Q a + 5) () /
      softmaxProbability z ()) = c * Q () - Real.log (rowPartition z Q c) :=
  tilt_log_ratio _ _ _ _ (probability_tilt z Q c 5) _

theorem excess_mass (z w : Bool → ℝ) :
    actionKL (fun _ => 2) z - actionKL (fun _ => 2) w =
      ∑ a, 2 * Real.log (softmaxProbability w a / softmaxProbability z a) :=
  tilt_KL_drop z w _ (by norm_num)

theorem deterministic_drop (z w : Bool → ℝ) :
    actionKL (fun i => if i then 1 else 0) z - actionKL (fun i => if i then 1 else 0) w =
      Real.log (softmaxProbability w true / softmaxProbability z true) := by
  simpa [Fintype.sum_bool] using tilt_KL_drop z w (fun i => if i then 1 else 0)
    (by intro a; cases a <;> norm_num)

theorem deterministic_score (z Q : Bool → ℝ) (c : ℝ) :
    c * Q true = actionKL (fun i => if i then 1 else 0) z -
      actionKL (fun i => if i then 1 else 0) (fun a => z a + c * Q a + 4) +
        Real.log (rowPartition z Q c) := by
  simpa [Fintype.sum_bool] using tilt_comparator_identity _ _ _ _ (probability_tilt z Q c 4)
    (fun i => if i then 1 else 0) (by intro a; cases a <;> norm_num) (by simp)

theorem old_comparator (z Q : Bool → ℝ) (c : ℝ) :
    c * (∑ a, softmaxProbability z a * Q a) =
      -actionKL (softmaxProbability z) (fun a => z a + c * Q a + 0) +
        Real.log (rowPartition z Q c) := by
  rw [tilt_comparator_identity _ _ _ _ (probability_tilt z Q c 0) _
    (softmaxProbability_nonneg z) (softmaxProbability_sum z), actionKL_self, zero_sub]

end Tests.TiltComparisonCanary
