import BanditRLProof.RL.TiltComparison

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 126–128.
Center the signal under the old row. The scaled new mean equals the new-to-old divergence plus the log partition.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem centered_partition_ge_one {A : Type*} [Fintype A] [Nonempty A]
    (z Q : A → ℝ) (c : ℝ) (hz : ∑ a, softmaxProbability z a * Q a = 0) :
    1 ≤ rowPartition z Q c := by
  have h (a : A) : c * (softmaxProbability z a * Q a) + softmaxProbability z a ≤
      softmaxProbability z a * Real.exp (c * Q a) := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (c * Q a))
      (softmaxProbability_nonneg z a)
    rwa [mul_add, mul_one, ← mul_left_comm c] at e
  have s := sum_le_sum (s := univ) (fun a _ => h a)
  rw [sum_add_distrib, ← Finset.mul_sum, hz, softmaxProbability_sum, mul_zero, zero_add] at s
  exact s

theorem tilt_gain_exact {A : Type*} [Fintype A] [Nonempty A]
    (z w Q : A → ℝ) (c : ℝ)
    (ht : ∀ a, softmaxProbability w a =
      softmaxProbability z a * Real.exp (c * Q a) / rowPartition z Q c) :
    c * (∑ a, softmaxProbability w a * Q a) =
      actionKL (softmaxProbability w) z + Real.log (rowPartition z Q c) := by
  have h := tilt_comparator_identity z w Q c ht (softmaxProbability w)
    (softmaxProbability_nonneg w) (softmaxProbability_sum w)
  rwa [actionKL_self, sub_zero] at h

theorem tilt_gain_sandwich {A : Type*} [Fintype A] [Nonempty A]
    (z w Q : A → ℝ) (c : ℝ)
    (ht : ∀ a, softmaxProbability w a =
      softmaxProbability z a * Real.exp (c * Q a) / rowPartition z Q c)
    (hz : ∑ a, softmaxProbability z a * Q a = 0) :
    0 ≤ Real.log (rowPartition z Q c) ∧
      Real.log (rowPartition z Q c) ≤ c * (∑ a, softmaxProbability w a * Q a) := by
  refine ⟨Real.log_nonneg (centered_partition_ge_one z Q c hz), ?_⟩
  rw [tilt_gain_exact z w Q c ht]
  exact le_add_of_nonneg_left
    (actionKL_nonneg _ _ (softmaxProbability_nonneg w) (softmaxProbability_sum w))

end BanditRLProof.PolicyGradient
