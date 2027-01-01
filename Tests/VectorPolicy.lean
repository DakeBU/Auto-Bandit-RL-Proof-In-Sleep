import BanditRLProof.RL.VectorPolicy
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.VectorPolicyCanary

open BanditRLProof.PolicyGradient

abbrev Board := EuclideanSpace ℝ (Bool × Bool)
abbrev neutral : Bool → Bool → ℝ := 0
abbrev ramp : Board := tableVector (fun _ a => if a then 3 else 1)
abbrev biased : Bool → Bool → ℝ := fun _ a => if a then Real.log 3 else 0

theorem zero_objective : DifferentiableAt ℝ
    (tableObjective (fun _ : Bool → Bool → ℝ => (0 : ℝ))) (tableVector neutral) :=
  table_objective_differentiable _ neutral (differentiableAt_const _)

theorem uniform_probability (s a : Bool) : softmaxProbability (neutral s) a = 1/2 := by
  norm_num [neutral, softmaxProbability, softmaxDenominator]

theorem biased_true (s : Bool) : softmaxProbability (biased s) true = 3/4 := by
  norm_num [biased, softmaxProbability, softmaxDenominator, Real.exp_log]

theorem biased_false (s : Bool) : softmaxProbability (biased s) false = 1/4 := by
  norm_num [biased, softmaxProbability, softmaxDenominator, Real.exp_log]

theorem genuine_score :
    HasGradientAt (tableObjective (fun z : Bool → Bool → ℝ =>
      Real.log (softmaxProbability (z true) false)))
      (scoreVector vectorPolicy (tableVector biased) (true,false)) (tableVector biased) :=
  vector_log_gradient _ _ _

theorem cross_row :
    scoreVector vectorPolicy (tableVector biased) (true,false) (false,true) = 0 := by
  rw [vector_score_coordinate]
  simp

theorem score_opposite :
    scoreVector vectorPolicy (tableVector biased) (true,false) (true,true) = -(3/4) := by
  rw [vector_score_coordinate, biased_true]
  norm_num

theorem score_selected :
    scoreVector vectorPolicy (tableVector biased) (true,false) (true,false) = 3/4 := by
  rw [vector_score_coordinate, biased_false]
  norm_num

end Tests.VectorPolicyCanary
