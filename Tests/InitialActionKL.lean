import BanditRLProof.RL.InitialActionKL
import Tests.ActionKL
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace Tests.InitialActionKLCanary

open BanditRLProof.PolicyGradient Tests.ActionKLCanary

theorem zero_atom_nonnegative (z : Bool → ℝ) :
    0 ≤ actionKL (fun i => if i then 1 else 0) z :=
  actionKL_nonneg _ _ (by intro a; cases a <;> norm_num) (by simp)

theorem one_action (z : Unit → ℝ) : 0 ≤ actionKL (fun _ => 1) z :=
  actionKL_nonneg _ _ (by simp) (by simp)

theorem initial_sharp : actionKL (fun i : Bool => if i then 1 else 0) 0 = Real.log 2 := by
  rw [actionKL_initial_identity _ (by intro a; cases a <;> norm_num)
    (by simp)]
  simp

theorem uniform_three :
    actionKL (fun _ : Fin 3 => 1/3) 0 =
      Real.log 3 + ∑ _i : Fin 3, (1/3) * Real.log (1/3) := by
  simpa using actionKL_initial_identity (fun _ : Fin 3 => 1/3) (by norm_num)
    (by norm_num)

theorem biased_start : actionKL (fun i : Bool => if i then 1/4 else 3/4) 0 ≤
    Real.log 2 := by
  simpa using actionKL_initial_bound (fun i : Bool => if i then 1/4 else 3/4)
    (by intro a; cases a <;> norm_num) (by norm_num [Fintype.sum_bool])

theorem single_cap : actionKL (fun _ : Unit => 1) 0 ≤ 0 := by
  simpa using actionKL_initial_bound (fun _ : Unit => 1) (by simp) (by simp)

end Tests.InitialActionKLCanary
