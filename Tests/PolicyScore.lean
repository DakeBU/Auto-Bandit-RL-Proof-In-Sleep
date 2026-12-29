import BanditRLProof.RL.PolicyScore
import Tests.TabularSoftmax
import Tests.DifferentiablePolicy
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.PolicyScoreCanary

open BanditRLProof.PolicyGradient Tests.TabularSoftmaxCanary Tests.DifferentiablePolicyCanary

def logits (x : ℝ) (a : Bool) := if a then x else -x
def slope (a : Bool) : ℝ := if a then 1 else -1

theorem logits_deriv (x : ℝ) (a : Bool) :
    HasDerivAt (fun u => logits u a) (slope a) x := by
  cases a
  · exact (hasDerivAt_id' x).neg
  · exact hasDerivAt_id' x

theorem zero_fair (a : Bool) : softmaxProbability (logits 0) a = 1/2 := by
  have h : logits 0 = fun _ => 0 := by funext b; cases b <;> simp [logits]
  rw [h]
  exact tied _ _

theorem score_at_zero (a : Bool) :
    HasDerivAt (fun u => Real.log (softmaxProbability (logits u) a)) (slope a) 0 := by
  have h := log_derivative logits slope 0 (logits_deriv 0) a
  norm_num [Fintype.sum_bool, zero_fair, slope] at h
  exact h

theorem score_center (x : ℝ) :
    (∑ a : Bool, softmaxProbability (logits x) a *
      deriv (fun u => Real.log (softmaxProbability (logits u) a)) x) = 0 :=
  centered_derivative logits x (fun a => (logits_deriv x a).differentiableAt)

theorem constant_shift (z : Bool → ℝ) (a : Bool) (x : ℝ) :
    HasDerivAt (fun u => Real.log (softmaxProbability (fun b => z b + u) a)) 0 x := by
  have h := log_derivative (fun u b => z b + u) (fun _ => 1) x
    (fun b => (hasDerivAt_id' x).const_add (z b)) a
  simpa only [mul_one, softmaxProbability_sum, sub_self] using h

theorem score_magnitude (a : Bool) :
    |deriv (fun u => Real.log (softmaxProbability (logits u) a)) 0| = 1 := by
  rw [(score_at_zero a).deriv]
  cases a <;> norm_num [slope]

end Tests.PolicyScoreCanary
