import BanditRLProof.RL.InitialActionKL

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 126–128.
Subtract two divergence costs for the same weights and recover the exact comparator identity for a normalized tilt.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem tilt_log_ratio {A : Type*} [Fintype A] [Nonempty A]
    (z w Q : A → ℝ) (c : ℝ)
    (ht : ∀ a, softmaxProbability w a =
      softmaxProbability z a * Real.exp (c * Q a) / rowPartition z Q c) (a : A) :
    Real.log (softmaxProbability w a / softmaxProbability z a) =
      c * Q a - Real.log (rowPartition z Q c) := by
  have hp := softmaxProbability_pos z a
  have hq := softmaxProbability_pos w a
  have hZ := row_partition_positive z Q c
  rw [Real.log_div hq.ne' hp.ne', ht a, Real.log_div (by positivity) hZ.ne',
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

theorem tilt_KL_drop {A : Type*} [Fintype A] [Nonempty A]
    (z w : A → ℝ)
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) :
    actionKL u z - actionKL u w =
      ∑ a, u a * Real.log (softmaxProbability w a / softmaxProbability z a) := by
  unfold actionKL
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro a _
  rcases (hu a).eq_or_lt with ha | ha
  · simp [← ha]
  have hp := (softmaxProbability_pos z a).ne'
  have hq := (softmaxProbability_pos w a).ne'
  rw [Real.log_div ha.ne' hp, Real.log_div ha.ne' hq, Real.log_div hq hp]
  ring

theorem tilt_comparator_identity {A : Type*} [Fintype A] [Nonempty A]
    (z w Q : A → ℝ) (c : ℝ)
    (ht : ∀ a, softmaxProbability w a =
      softmaxProbability z a * Real.exp (c * Q a) / rowPartition z Q c)
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (hs : ∑ a, u a = 1) :
    c * (∑ a, u a * Q a) =
      actionKL u z - actionKL u w + Real.log (rowPartition z Q c) := by
  rw [tilt_KL_drop z w u hu]
  simp only [tilt_log_ratio z w Q c ht, mul_sub, sum_sub_distrib,
    ← Finset.sum_mul, hs, one_mul, sub_add_cancel]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun a _ => mul_left_comm _ _ _

end BanditRLProof.PolicyGradient
