import BanditRLProof.OnlineLogisticPenalty
import Tests.OnlinePenaltyTraining
import Tests.OnlinePenaltyRates
import Tests.OnlineSVMRates
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineLogisticPenaltyCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltyTrainingCanary Tests.OnlinePenaltyRatesCanary Tests.OnlineSVMRatesCanary

theorem logistic_initial : empirical (logisticLoss feat alternating) 0 = Real.log 2 :=
  logistic_at_zero_parameter feat alternating

theorem logistic_cap : empirical (logisticLoss feat alternating) 0 ≤ 1 :=
  logistic_zero_cap feat alternating

theorem two_signs_logistic : penaltyGuarantee 2 2 (logisticLoss feat alternating) :=
  logistic_penalty_rates 2 (by norm_num) feat alternating signs 2 feature_bound

theorem zero_feature_logistic :
    penaltyGuarantee 2 0 (logisticLoss (fun _ => (0:ℝ)) alternating) :=
  logistic_penalty_rates 2 (by norm_num) _ alternating signs 0 (by simp)

theorem zero_feature_cost (x : ℝ) :
    empirical (penaltySample 2 (logisticLoss (fun _ => (0:ℝ)) alternating)) x =
      x^2 + Real.log 2 := by
  rw [penalty_mean]
  norm_num [empirical,logisticLoss,Real.norm_eq_abs,sq_abs,Fin.sum_univ_two]

theorem old_feature_zero (x : ℝ) :
    empirical (logisticLoss (fun _ => (0:ℝ)) alternating) x = Real.log 2 :=
  logistic_zero _ alternating (by simp) x

theorem different_quantifiers :
    (∀ x : ℝ, empirical (logisticLoss (fun _ => (0:ℝ)) alternating) x = Real.log 2) ∧
    (∀ z : Fin 2 → ℝ, empirical (logisticLoss z alternating) 0 = Real.log 2) :=
  ⟨old_feature_zero,fun z => logistic_at_zero_parameter z alternating⟩

end Tests.OnlineLogisticPenaltyCanary
