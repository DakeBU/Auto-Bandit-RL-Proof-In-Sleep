import BanditRLProof.RL.NaturalStep

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
Establish the shifted denominator and normalized exponential action rule for any finite softmax row.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem row_partition_positive {A : Type*} [Fintype A] [Nonempty A]
    (z Q : A → ℝ) (c : ℝ) :
    0 < rowPartition z Q c := by
  exact sum_pos (fun a _ => mul_pos (softmaxProbability_pos _ _) (Real.exp_pos _))
    univ_nonempty

theorem partition_as_ratio {A : Type*} [Fintype A] [Nonempty A]
    (z Q : A → ℝ) (c : ℝ) (t : ℝ) :
    softmaxDenominator (fun a => z a + c * Q a + t) =
      softmaxDenominator z * rowPartition z Q c * Real.exp t := by
  have h := (softmaxDenominator_pos z).ne'
  unfold rowPartition
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro a _
  rw [Real.exp_add, Real.exp_add]
  unfold softmaxProbability
  field_simp

theorem probability_tilt {A : Type*} [Fintype A] [Nonempty A]
    (z Q : A → ℝ) (c : ℝ) (t : ℝ) (a : A) :
    softmaxProbability (fun b => z b + c * Q b + t) a =
      softmaxProbability z a * Real.exp (c * Q a) / rowPartition z Q c := by
  have h := (softmaxDenominator_pos z).ne'
  have ht := (Real.exp_pos t).ne'
  unfold softmaxProbability
  rw [partition_as_ratio, Real.exp_add, Real.exp_add]
  field_simp

end BanditRLProof.PolicyGradient
