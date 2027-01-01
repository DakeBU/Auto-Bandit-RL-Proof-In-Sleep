import BanditRLProof.RL.FixedPriorAverage
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Split the loss at the active, correct and incorrect stopping regions. Track one ordinary and one weighted residual.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def testResidual (b x s z : ℝ) : ℝ :=
  if |s| < b then z-x else 0

def lossCeiling (b x s : ℝ) : ℝ :=
  if |s| < b ∨ s ≤ -b then 2*x else 0

theorem frozen_right (b x s : ℝ) (hb : 0 < b) (h : b ≤ s) :
    lossCeiling b x s = 0 := by
  have hh : ¬ |s| < b := not_lt.mpr (h.trans (le_abs_self s))
  have hn : ¬ s ≤ -b := by linarith
  simp [lossCeiling,hh,hn]

theorem error_weight (b x s : ℝ) (hx : 0 ≤ x) (h : s ≤ -b) :
    1 ≤ Real.exp (-x*b) * Real.exp (-x*s) := by
  rw [← Real.exp_add,Real.one_le_exp_iff]
  nlinarith only [mul_le_mul_of_nonneg_left h hx]

theorem residual_exponential (b s z x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (hz : |z| ≤ 1) :
    Real.exp (-x * stoppedAdd b s z) ≤
      Real.exp (-x*s) - x*(Real.exp (-x*s)*testResidual b x s z) := by
  refine (barrier_exponential b s z x hx hu hz).trans ?_
  unfold testResidual
  split_ifs <;> apply le_of_eq <;> ring

theorem loss_balance (b s z x c : ℝ) (hx : 0 ≤ x) (hc : c ≤ lossCeiling b x s) :
    c ≤ 2*(stoppedAdd b s z-s) - 2*testResidual b x s z +
      (2*x*Real.exp (-x*b))*Real.exp (-x*s) := by
  apply hc.trans
  unfold stoppedAdd testResidual lossCeiling
  by_cases ht : |s| < b
  · simp only [ht,true_or,if_true]
    linarith only [show 0 ≤ 2*x*Real.exp (-x*b)*Real.exp (-x*s) by positivity]
  · by_cases hl : s ≤ -b
    · simp only [ht,hl,or_true,if_true,if_false]
      linarith only [mul_le_mul_of_nonneg_left (error_weight b x s hx hl) hx]
    · simp only [ht,hl,or_self,if_false,sub_self,mul_zero,zero_add]
      positivity

end BanditRLProof.RL.FixedPrior
