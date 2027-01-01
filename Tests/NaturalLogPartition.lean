import BanditRLProof.RL.NaturalLogPartition
import BanditRLProof.RL.ComparatorVisits
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalLogPartitionCanary

open BanditRLProof.PolicyGradient

abbrev stay : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)
abbrev flat : Bool → Bool → ℝ := 0
abbrev localV := logitReturn stay (Measure.dirac false) (1/2) lockedPay
abbrev remoteV := logitReturn stay (Measure.dirac true) (1/2) lockedPay
abbrev Param := EuclideanSpace ℝ (Bool × Bool)

theorem stay_apply (x : Bool × Bool) : stay x = Measure.dirac x.1 := by
  rw [stay,Kernel.deterministic_apply]

abbrev localWeight := policyVisits stay (Measure.dirac false) (1/2) flat
abbrev remoteWeight := policyVisits stay (Measure.dirac true) (1/2) flat

theorem missing_positive_log : naturalLogZ stay (1/2) lockedPay (Real.log 2) flat true =
    Real.log (5/4) :=
  congrArg Real.log (locked_partition stay stay_apply)

theorem signed_log : 0 ≤ naturalLogZ stay (1/2) lockedPay (-3) flat true :=
  natural_log_nonneg stay _ (by norm_num) (by norm_num) _ locked_pay_range _ _ _

theorem at_zero_log : naturalLogZ stay 0 lockedPay 0 flat false = 0 := by
  simp only [naturalLogZ, rowPartition, zero_div, zero_mul, Real.exp_zero, mul_one,
    softmaxProbability_sum, Real.log_one]

theorem missing_log_omitted (c : ℝ) : visitedLogZ stay (Measure.dirac false) (1/2) lockedPay c flat true = 0 := by
  have h : localWeight true = 0 := locked_missing_state stay stay_apply
  change (if 0 < localWeight true then _ else _) = _
  simp [h]

theorem unrestricted_zero_start (a : Bool) :
    0 ≤ visitedLogZ stay (0 : Measure Bool) 0 lockedPay (-4) flat a :=
  visited_log_nonneg _ _ _ le_rfl zero_lt_one _ locked_pay_range _ _ _

theorem real_start : 0 < remoteWeight true := by
  letI := softmax_table_markov flat
  exact visit_positive stay _ _ (1/2) (by norm_num) (by norm_num) true (by simp [measureReal_def])

theorem included_at_start : visitedLogZ stay (Measure.dirac true) (1/2) lockedPay (Real.log 2) flat true =
    Real.log (5/4) :=
  (show visitedLogZ stay (Measure.dirac true) (1/2) lockedPay (Real.log 2) flat true =
    naturalLogZ stay (1/2) lockedPay (Real.log 2) flat true from if_pos real_start).trans
      missing_positive_log

theorem unchanged_difference :
    remoteV flat - remoteV flat =
      (∑ s, remoteWeight s * rowAdvantage stay (1/2) lockedPay flat flat s) / (1-1/2) :=
  return_difference_rows stay (Measure.dirac true) (1/2) (by norm_num) (by norm_num)
    _ locked_pay_range _ _

theorem zero_discount_return (w : Bool → Bool → ℝ) :
    logitReturn stay (Measure.dirac false) 0 lockedPay w -
      logitReturn stay (Measure.dirac false) 0 lockedPay flat =
        ∑ s, policyVisits stay (Measure.dirac false) 0 w s *
          rowAdvantage stay 0 lockedPay flat w s := by
  simpa using return_difference_rows stay (Measure.dirac false) 0 le_rfl zero_lt_one
    _ locked_pay_range flat w

end Tests.NaturalLogPartitionCanary
