import BanditRLProof.RL.FisherKernel
import Tests.VectorPolicy
import Tests.FisherAction
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.FisherKernelCanary

open BanditRLProof.PolicyGradient Tests.VectorPolicyCanary Tests.FisherActionCanary

abbrev singleRow : Board := tableVector (fun s a => if s then 0 else if a then 1 else -1)

theorem symmetric_test (x y : Board) :
    inner ℝ (logitFisher biased (fun _ => -2) x) y =
      inner ℝ x (logitFisher biased (fun _ => -2) y) :=
  fisher_symmetric _ _ _ _

theorem nonnegative_test (w : Board) : 0 ≤ inner ℝ w
    (logitFisher biased (fun s => if s then 1 else 0) w) :=
  fisher_nonnegative _ _ (by intro s; split <;> norm_num) w

theorem signed_counterexample :
    inner ℝ ramp (logitFisher neutral (fun _ => -1) ramp) = -2 := by
  rw [fisher_product]
  norm_num [logitRowMean, neutral, softmaxProbability, softmaxDenominator, tableVector, ramp]

theorem constant_kernel (c : Bool → ℝ) :
    logitFisher biased (fun _ => 1) (tableVector (fun s _ => c s)) = 0 := by
  rw [fisher_kernel_iff]
  exact fun _ _ _ _ => rfl

theorem free_row :
    logitFisher biased (fun s => if s then 1 else 0) singleRow = 0 := by
  rw [fisher_kernel_iff]
  intro s hs a b
  cases s
  · simp at hs
  · rfl

theorem row_blocked :
    logitFisher biased (fun _ => 1) singleRow ≠ 0 := by
  intro h
  have q := (fisher_kernel_iff _ _ _).mp h false one_ne_zero true false
  norm_num [singleRow, tableVector] at q

theorem one_action (x : Bool → Unit → ℝ) (d : Bool → ℝ)
    (w : EuclideanSpace ℝ (Bool × Unit)) : logitFisher x d w = 0 := by
  rw [fisher_kernel_iff]
  exact fun _ _ a b => by cases a; cases b; rfl

theorem no_states (x : Empty → Bool → ℝ) (d : Empty → ℝ)
    (w : EuclideanSpace ℝ (Empty × Bool)) : logitFisher x d w = 0 := by
  rw [fisher_kernel_iff]
  exact fun s => s.elim

end Tests.FisherKernelCanary
