import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Sum reciprocal square roots from one through the horizon. The squared update bounds sum to a harmonic number.
-/

open Finset

noncomputable section
namespace BanditRL.OnlineTraining

theorem root_mass (T : ℕ) :
    2 * Real.sqrt ((T : ℝ) + 1) - 2 ≤
      ∑ t ∈ range T, 1 / Real.sqrt ((t : ℝ) + 1) := by
  induction T with
  | zero => norm_num
  | succ t ih =>
    rw [sum_range_succ, Nat.cast_succ]
    have h : 0 < Real.sqrt ((t : ℝ) + 1) := by positivity
    have he : 2 * Real.sqrt ((t : ℝ) + 1 + 1) - 2 * Real.sqrt ((t : ℝ) + 1) ≤
        1 / Real.sqrt ((t : ℝ) + 1) := by
      rw [le_div_iff₀ h]
      nlinarith [sq_nonneg (Real.sqrt ((t : ℝ) + 1 + 1) - Real.sqrt ((t : ℝ) + 1)),
        Real.sq_sqrt (show 0 ≤ (t : ℝ) + 1 + 1 by positivity),
        Real.sq_sqrt (show 0 ≤ (t : ℝ) + 1 by positivity)]
    linarith

theorem reciprocal_energy (T : ℕ) (hT : 0 < T) (R : ℝ) (hR : 0 < R) :
    (∑ t ∈ range T, (1 / (R * Real.sqrt ((t : ℝ) + 1)) * R) ^ 2) =
      (∑ t ∈ range T, 1 / ((t : ℝ) + 1)) ∧
    (∑ t ∈ range T, 1 / ((t : ℝ) + 1)) ≤ 1 + Real.log (T : ℝ) := by
  constructor
  · apply sum_congr rfl
    intro t _
    have sqrtpos : 0 < Real.sqrt ((t : ℝ) + 1) := by positivity
    rw [show 1 / (R * Real.sqrt ((t : ℝ)+1)) * R =
      1 / Real.sqrt ((t : ℝ)+1) by field_simp, div_pow, one_pow, Real.sq_sqrt (by positivity)]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.ne'
    simpa [harmonic, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div] using
      harmonic_le_one_add_log (n+1)

end BanditRL.OnlineTraining
