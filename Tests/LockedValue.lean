import BanditRLProof.RL.LockedValue
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LockedValueCanary

open BanditRLProof.PolicyGradient

abbrev stay : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.fst (measurable_of_countable _)
abbrev flat : Bool → Bool → ℝ := 0
abbrev localV := logitReturn stay (Measure.dirac false) (1/2) lockedPay
abbrev remoteV := logitReturn stay (Measure.dirac true) (1/2) lockedPay
abbrev Param := EuclideanSpace ℝ (Bool × Bool)

theorem stay_apply (x : Bool × Bool) : stay x = Measure.dirac x.1 := by
  rw [stay,Kernel.deterministic_apply]

theorem step_positive : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem bounded_rewards : ∀ x, lockedPay x ∈ Set.Icc 0 1 := locked_pay_range

theorem never_pays (a : Bool) : lockedPay (false,a) = 0 := by simp [lockedPay]

theorem conditional_reward : lockedPay (true,true) = 1 ∧ lockedPay (true,false) = 0 := by
  simp [lockedPay]

theorem flat_objective (z : Bool → Bool → ℝ) : localV z = 0 :=
  (locked_return stay stay_apply z false).trans rfl

theorem remote_start : remoteV flat = 1 := by
  unfold remoteV
  rw [locked_return stay stay_apply]
  norm_num [flat,softmaxProbability,softmaxDenominator]

end Tests.LockedValueCanary
