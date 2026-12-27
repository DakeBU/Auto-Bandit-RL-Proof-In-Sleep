import BanditRLProof.RL.FisherAction
import Tests.VectorPolicy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.FisherActionCanary

open BanditRLProof.PolicyGradient Tests.VectorPolicyCanary

theorem uniform_average (s : Bool) : logitRowMean neutral ramp s = 2 := by
  norm_num [logitRowMean, neutral, softmaxProbability, softmaxDenominator, ramp, tableVector]

theorem biased_average (s : Bool) : logitRowMean biased ramp s = 5/2 := by
  norm_num [logitRowMean, biased_true, biased_false, ramp, tableVector]

theorem signed_direction : inner ℝ (scoreVector vectorPolicy (tableVector biased)
    (false,false)) ramp = -(3/2) := by
  rw [vector_score_inner, biased_average]
  norm_num [ramp, tableVector]

theorem centered_action (s : Bool) :
    ∑ a, softmaxProbability (biased s) a * (ramp (s,a) - 5/2) = 0 := by
  rw [← biased_average s]
  exact logit_row_center _ _ _

theorem weighted_positive (s : Bool) :
    logitFisher biased (fun _ => 2) ramp (s,true) = 3/4 := by
  rw [fisher_action, biased_true, biased_average]
  norm_num [ramp, tableVector]

theorem weighted_negative (s : Bool) :
    logitFisher biased (fun _ => 2) ramp (s,false) = -(3/4) := by
  rw [fisher_action, biased_false, biased_average]
  norm_num [ramp, tableVector]

theorem absent_row (w : Board) (a : Bool) :
    logitFisher biased (fun s => if s then 1 else 0) w (false,a) = 0 := by
  rw [fisher_action]
  simp

end Tests.FisherActionCanary
