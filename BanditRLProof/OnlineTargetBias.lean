import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 57.
Locate the real target using both endpoints of the admissible interval.
-/

noncomputable section
namespace BanditRL.OnlineLower

def targetBias (T : ℕ) (A : ℝ) : ℝ :=
  Real.sqrt T/2 * Real.sqrt (2*A-1)

theorem horizon_minimum (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) : 4 ≤ T := by
  have hh : (2:ℝ) ≤ Real.sqrt T := by linarith
  have h : (4:ℝ) ≤ T := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ T by positivity)]
  exact_mod_cast h

theorem nested_power (t : ℝ) (ht : 0 ≤ t) :
    Real.sqrt t * Real.sqrt (Real.sqrt t) = t ^ (3/4:ℝ) := by
  simp only [Real.sqrt_eq_rpow]
  rw [← Real.rpow_mul ht, ← Real.rpow_add_of_nonneg ht (by norm_num) (by norm_num)]
  norm_num

theorem target_interval (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) :
    1 ≤ targetBias T A ∧ targetBias T A ≤ (T:ℝ) ^ (3/4:ℝ)/2 := by
  have hn : 1 ≤ Real.sqrt (2*A-1) := by
    simpa using Real.sqrt_le_sqrt (show 1 ≤ 2*A-1 by linarith)
  unfold targetBias
  rw [← nested_power _ (by positivity)]
  constructor
  · exact one_le_mul_of_one_le_of_one_le (ha.trans hu) hn
  · have hp := Real.sqrt_le_sqrt (show 2*A-1 ≤ Real.sqrt T by linarith)
    convert mul_le_mul_of_nonneg_left hp (div_nonneg (Real.sqrt_nonneg (T:ℝ)) (by norm_num : (0:ℝ) ≤ 2)) using 1
    ring

end BanditRL.OnlineLower
