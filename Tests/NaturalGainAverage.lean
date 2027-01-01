import BanditRLProof.RL.NaturalGainAverage
import Tests.NaturalLogPartition
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalGainAverageCanary

open BanditRLProof.PolicyGradient Tests.NaturalLogPartitionCanary

abbrev stepF (η : ℝ) := naturalStep stay (Measure.dirac false) (1/2) lockedPay η flat
abbrev stepT (η : ℝ) := naturalStep stay (Measure.dirac true) (1/2) lockedPay η flat

theorem negative_gain :
    visitedLogZ stay (Measure.dirac true) (1/2) lockedPay (-1) flat true ≤
      -1 / (1-1/2) * rowAdvantage stay (1/2) lockedPay flat (stepT (-1)) true :=
  natural_row_gain stay (Measure.dirac true) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range _ _ _

theorem zero_gain :
    visitedLogZ stay (Measure.dirac false) (1/2) lockedPay 0 flat true ≤ 0 := by
  simpa using natural_row_gain stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 0 flat true

theorem signed_occupancy :
    (∑ s, policyVisits stay (Measure.dirac false) (1/2) (stepT (-1)) s *
      visitedLogZ stay (Measure.dirac true) (1/2) lockedPay (-1) flat s) ≤
      -1 * (localV (stepT (-1)) - localV flat) :=
  natural_occupancy_gain stay (Measure.dirac true) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range (-1) flat _

theorem zero_occupancy :
    (∑ s, policyVisits stay (Measure.dirac true) (1/2) (stepF 0) s *
      visitedLogZ stay (Measure.dirac false) (1/2) lockedPay 0 flat s) ≤ 0 := by
  unfold stepF
  simpa only [zero_mul] using natural_occupancy_gain stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 0 flat (Measure.dirac true)

theorem evaluate_elsewhere (η : ℝ) :
    (1-1/2) * (∑ s, (Measure.dirac true).real {s} *
      visitedLogZ stay (Measure.dirac false) (1/2) lockedPay η flat s) ≤
      ∑ s, remoteWeight s * visitedLogZ stay (Measure.dirac false) (1/2) lockedPay η flat s :=
  visit_log_comparison stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range η flat flat _

theorem compare_at_zero (η : ℝ) :
    (1-0) * (∑ s, (Measure.dirac false).real {s} *
      visitedLogZ stay (Measure.dirac true) 0 lockedPay η flat s) ≤
      ∑ s, policyVisits stay (Measure.dirac false) 0 flat s *
        visitedLogZ stay (Measure.dirac true) 0 lockedPay η flat s :=
  visit_log_comparison stay _ 0 le_rfl zero_lt_one _ locked_pay_range _ _ _ _

end Tests.NaturalGainAverageCanary
