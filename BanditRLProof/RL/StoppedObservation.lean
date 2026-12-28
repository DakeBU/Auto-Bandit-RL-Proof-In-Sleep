import BanditRLProof.Exp3ComparatorBernstein
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Freeze the sum at the barrier, bound a possible overshoot and control the exponential of one stopped update.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def stoppedAdd (b s z : ℝ) : ℝ :=
  if |s| < b then s+z else s

theorem barrier_fixed (b s z : ℝ) (hs : b ≤ |s|) :
    stoppedAdd b s z = s := by
  exact if_neg (not_lt.mpr hs)

theorem barrier_overshoot (b s z : ℝ) (hs : |s| ≤ b+1) (hz : |z| ≤ 1) :
    |stoppedAdd b s z| ≤ b+1 := by
  unfold stoppedAdd
  split_ifs with h
  · exact (abs_add_le _ _).trans (add_le_add h.le hz)
  · exact hs

theorem barrier_exponential (b s z x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (hz : |z| ≤ 1) :
    Real.exp (-x * stoppedAdd b s z) ≤
      Real.exp (-x*s) * (1 + x*(if |s| < b then x-z else 0)) := by
  unfold stoppedAdd
  split_ifs with h
  · have ha : |-x*z| ≤ 1 := by
      rw [abs_mul,abs_neg,abs_of_nonneg hx]
      exact (mul_le_mul_of_nonneg_left hz hx).trans (by simpa using hu)
    rw [mul_add,Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    refine (Concentration.exp_le_one_add_self_add_sq_of_abs_le_one ha).trans ?_
    have hs : z^2 ≤ 1 := by
      obtain ⟨hl,hr⟩ := abs_le.mp hz
      nlinarith
    nlinarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg x)]
  · simp

end BanditRLProof.RL.FixedPrior
