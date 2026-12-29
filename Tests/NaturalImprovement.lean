import BanditRLProof.RL.NaturalImprovement
import Tests.NaturalLogPartition
import Tests.NaturalGainAverage
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalImprovementCanary

open BanditRLProof.PolicyGradient Tests.NaturalLogPartitionCanary Tests.NaturalGainAverageCanary

theorem masked_gain_bound :
    (1-1/2) / 1 * (∑ s, (Measure.dirac true).real {s} *
      visitedLogZ stay (Measure.dirac false) (1/2) lockedPay 1 flat s) ≤ remoteV (stepF 1) - remoteV flat :=
  (visited_improvement stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 1 zero_lt_one flat _).2

theorem masked_gain_nonnegative :
    0 ≤ (1-1/2) / 1 * (∑ s, (Measure.dirac true).real {s} *
      visitedLogZ stay (Measure.dirac false) (1/2) lockedPay 1 flat s) :=
  (visited_improvement stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 1 zero_lt_one flat _).1

theorem other_start_monotone (η : ℝ) (h : 0 < η) :
    remoteV flat ≤ remoteV (stepF η) :=
  natural_monotone stay (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range η h flat _

theorem same_start_monotone :
    remoteV flat ≤ remoteV (stepT 2) :=
  natural_monotone stay (Measure.dirac true) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range 2 (by norm_num) flat _

abbrev changeState : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic (fun x => !x.1) (measurable_of_countable _)

theorem second_visited : 0 < policyVisits changeState (Measure.dirac false) (1/2) flat true := by
  letI := softmax_table_markov flat
  have h := visit_positive changeState (softmaxTable flat) (Measure.dirac false) (1/2)
    (by norm_num) (by norm_num) false (by simp [measureReal_def])
  apply visited_successor_positive changeState _ _ (by norm_num) (by norm_num)
    flat (false,true) true h
  norm_num [changeState,Kernel.deterministic_apply,measureReal_def]

theorem covered_other :
    (1-1/2) / 1 * (∑ s, (Measure.dirac true).real {s} *
      naturalLogZ changeState (1/2) lockedPay 1 flat s) ≤
      logitReturn changeState (Measure.dirac true) (1/2) lockedPay
        (naturalStep changeState (Measure.dirac false) (1/2) lockedPay 1 flat) -
      logitReturn changeState (Measure.dirac true) (1/2) lockedPay flat := by
  refine (lemma_10_7_supported changeState (Measure.dirac false) (1/2) (by norm_num)
    (by norm_num) _ locked_pay_range 1 zero_lt_one flat (Measure.dirac true) ?_).2
  rintro (_|_) h
  · simp [measureReal_def] at h
  · exact second_visited

end Tests.NaturalImprovementCanary
