import BanditRLProof.RL.DifferentiablePolicy
import Tests.TabularSoftmax
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.DifferentiablePolicyCanary

open BanditRLProof.PolicyGradient Tests.TabularSoftmaxCanary

def feature (_ : Unit) (a : Bool) (_ : Fin 1) : ℝ := if a then 1 else -1

theorem table_map :
    Differentiable ℝ (fun θ : Bool → Bool → ℝ => fun s a => softmaxProbability (θ s) a) :=
  tabular_policy

theorem feature_map :
    Differentiable ℝ (fun (θ : Fin 1 → ℝ) s =>
      softmaxProbability (fun b => ∑ j, θ j * feature s b j)) :=
  (log_linear_policy feature).1

theorem empty_features (θ : Fin 0 → ℝ) (a : Bool) :
    softmaxProbability (fun _ : Bool => ∑ j, θ j * (0:ℝ)) a = 1/2 := by
  simpa using tied 0 a

def curved (θ : Fin 1 → ℝ) (s a : Bool) : ℝ := if s = a then (θ 0)^2 else 0

theorem curved_smooth (s a : Bool) : Differentiable ℝ (fun θ => curved θ s a) := by
  by_cases h : s = a
  · simp only [curved, if_pos h]
    exact (differentiable_apply 0).pow 2
  · simp only [curved, if_neg h]
    exact differentiable_const _

theorem curved_map :
    Differentiable ℝ (fun θ s => softmaxProbability (curved θ s)) :=
  (neural_policy curved curved_smooth).1

end Tests.DifferentiablePolicyCanary
