import BanditRLProof.RL.CoveredImprovement
import Tests.NaturalLogPartition
import Tests.NaturalGainAverage
import Tests.NaturalImprovement
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.CoveredImprovementCanary

open BanditRLProof.PolicyGradient Tests.NaturalLogPartitionCanary Tests.NaturalGainAverageCanary Tests.NaturalImprovementCanary

theorem covered_training :
    (1-1/2) / 2 * (∑ s, (Measure.dirac true).real {s} * naturalLogZ stay (1/2) lockedPay 2 flat s)
      ≤ remoteV (stepT 2) - remoteV flat :=
  (lemma_10_7_same_start stay (Measure.dirac true) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 2 (by norm_num) flat).2

theorem covered_training_zero :
    0 ≤ (1-0) / 2 * (∑ s, (Measure.dirac false).real {s} *
      naturalLogZ stay 0 lockedPay 2 flat s) :=
  (lemma_10_7_same_start stay _ 0 le_rfl zero_lt_one _ locked_pay_range
    2 (by norm_num) flat).1

theorem visited_state_bound :
    letI := softmax_table_markov flat
    letI := softmax_table_markov (stepT 2)
    (1-1/2) / 2 * naturalLogZ stay (1/2) lockedPay 2 flat true ≤
      stateValue stay (softmaxTable (stepT 2)) lockedPay (1/2) true -
        stateValue stay (softmaxTable flat) lockedPay (1/2) true :=
  natural_state_gain stay (Measure.dirac true) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 2 (by norm_num) flat true real_start

theorem reached_state_bound :
    let w := naturalStep changeState (Measure.dirac false) (1/2) lockedPay 1 flat
    letI := softmax_table_markov flat
    letI := softmax_table_markov w
    (1-1/2) / 1 * naturalLogZ changeState (1/2) lockedPay 1 flat true ≤
      stateValue changeState (softmaxTable w) lockedPay (1/2) true -
        stateValue changeState (softmaxTable flat) lockedPay (1/2) true :=
  natural_state_gain changeState _ _ (by norm_num) (by norm_num) _ locked_pay_range
    1 zero_lt_one flat true second_visited

theorem strict_failure :
    remoteV (stepF (Real.log 2)) - remoteV flat <
      (1-1/2) / Real.log 2 * (∑ s, (Measure.dirac true).real {s} *
        naturalLogZ stay (1/2) lockedPay (Real.log 2) flat s) :=
  locked_actual_gain_failure stay stay_apply

theorem strict_failure_number :
    remoteV (stepF (Real.log 2)) - remoteV flat <
      (1-1/2) / Real.log 2 * Real.log (5/4) := by
  have e := start_at_point true (naturalLogZ stay (1/2) lockedPay (Real.log 2) flat)
  rw [missing_positive_log] at e
  rw [← e]
  exact strict_failure

end Tests.CoveredImprovementCanary
