import BanditRLProof.RL.NaturalTilt
import Tests.RowTilt
import Tests.NaturalRows
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.NaturalTiltCanary

open BanditRLProof.PolicyGradient Tests.RowTiltCanary Tests.NaturalRowsCanary

abbrev trained (η : ℝ) := naturalStep stay (Measure.dirac true) (1/2) lockedPay η flat

theorem visited_offset (η : ℝ) (a : Bool) :
    trained η true a = flat true a + η / (1-1/2) * lockedAdv stay true a +
      η * logitRowMean flat (naturalDirection stay (Measure.dirac true) (1/2) lockedPay flat) true :=
  natural_step_supported stay _ _ (by norm_num) (by norm_num)
    lockedPay locked_pay_range η flat _ remote_positive a

theorem visited_policy (η : ℝ) (a : Bool) :
    softmaxProbability (trained η true) a = softmaxProbability (flat true) a *
      Real.exp (η / (1-1/2) * lockedAdv stay true a) /
        rowPartition (flat true) (lockedAdv stay true) (η / (1-1/2)) :=
  natural_policy_supported stay _ _ (by norm_num) (by norm_num)
    lockedPay locked_pay_range η flat _ remote_positive a

theorem visited_partition :
    rowPartition (flat true) (lockedAdv stay true) (Real.log 2 / (1-1/2)) = 5/4 :=
  locked_partition stay stay_apply

theorem visited_paying_probability :
    softmaxProbability (trained (Real.log 2) true) true = 4/5 := by
  rw [visited_policy, visited_partition, locked_advantage stay stay_apply]
  rw [show Real.log 2 / (1-1/2) * (if true then 1/2 else -(1/2)) = Real.log 2 by
    simp only [if_true]; ring, Real.exp_log (by norm_num)]
  norm_num [flat, softmaxProbability, softmaxDenominator]

theorem zero_rate_policy (a : Bool) :
    softmaxProbability (trained 0 true) a = softmaxProbability (flat true) a := by
  rw [visited_policy, zero_div, zero_rate]
  simp

end Tests.NaturalTiltCanary
