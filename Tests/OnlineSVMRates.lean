import BanditRLProof.OnlineSVMRates
import Tests.OnlinePenaltyTraining
import Tests.OnlinePenaltyRates
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineSVMRatesCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltyTrainingCanary Tests.OnlinePenaltyRatesCanary

def feat (_ : Fin 2) : ℝ := 2
def alternating (i : Fin 2) : ℝ := if i = 0 then 1 else -1

theorem signs (i : Fin 2) : alternating i = -1 ∨ alternating i = 1 := by
  unfold alternating
  split <;> simp

theorem feature_bound (i : Fin 2) : ‖feat i‖ ≤ 2 := by norm_num [feat]

theorem hinge_initial : empirical (labeledHinge feat alternating) 0 = 1 :=
  hinge_zero feat alternating

theorem hinge_nonnegative (x : ℝ) : 0 ≤ empirical (labeledHinge feat alternating) x :=
  hinge_floor feat alternating x

theorem continuous_hinge_mean : Continuous (empirical (labeledHinge feat alternating)) :=
  hinge_continuous feat alternating

theorem two_signs_svm : penaltyGuarantee 2 2 (labeledHinge feat alternating) :=
  svm_rates 2 (by norm_num) feat alternating signs 2 feature_bound

theorem aligned_svm : penaltyGuarantee 2 2 (labeledHinge feat (fun _ => 1)) :=
  svm_rates 2 (by norm_num) feat _ (fun _ => Or.inr rfl) 2 feature_bound

theorem at_margin : empirical (penaltySample 2 (labeledHinge feat (fun _ => 1))) (1/2) = 1/4 := by
  have e (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y
  rw [penalty_mean]
  norm_num [empirical,labeledHinge,sourceHinge,feat,e,Fin.sum_univ_two,Real.norm_eq_abs]

theorem zero_feature_svm : penaltyGuarantee 2 0 (labeledHinge (fun _ => (0:ℝ)) alternating) :=
  svm_rates 2 (by norm_num) _ alternating signs 0 (by simp)

theorem aligned_objective (x : ℝ) :
    empirical (penaltySample 2 (labeledHinge feat (fun _ => 1))) x = x^2 + max (1-2*x) 0 := by
  have e (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
  rw [penalty_mean]
  norm_num [empirical,labeledHinge,sourceHinge,feat,e,Fin.sum_univ_two,Real.norm_eq_abs,sq_abs]

theorem best_at_margin (x : ℝ) :
    empirical (penaltySample 2 (labeledHinge feat (fun _ => 1))) (1/2) ≤
    empirical (penaltySample 2 (labeledHinge feat (fun _ => 1))) x := by
  rw [at_margin,aligned_objective]
  rcases le_total x (1/2) with h | h
  · nlinarith [le_max_left (1-2*x) (0:ℝ),sq_nonneg (x-1/2)]
  · nlinarith [le_max_right (1-2*x) (0:ℝ),sq_nonneg (x-1/2)]

end Tests.OnlineSVMRatesCanary
