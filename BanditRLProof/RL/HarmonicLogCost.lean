import BanditRLProof.RL.TabularCharges

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79, 80, 84.
Check the printed logarithmic estimate on one episode and find the best uniform multiplier.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def tabularPenalty (S H : ℕ) (c L : ℝ) (n : ℕ) : ℝ :=
  c * (H : ℝ)^2 * S * L / ((n : ℝ) + 1)

theorem harmonic_sum_counterexample (x a : ℕ → ℕ → Fin 1) (c L : ℝ) (hc : 0 < c) (hl : 0 < L) :
    c * L * Real.log (1 + 1) <
      ∑ k ∈ range 1, ∑ h ∈ range 1, tabularPenalty 1 1 c L (stageVisits x a h k (x k h, a k h)) := by
  simp only [sum_range_one, stage_visits_eq, range_zero, sum_empty, tabularPenalty]
  norm_num
  exact mul_lt_of_lt_one_right (mul_pos hc hl) (by linarith [Real.log_two_lt_d9])

theorem reciprocal_log_step (j : ℕ) :
    Real.log 2 * (1 / ((j : ℝ) + 1)) ≤ Real.log ((j : ℝ) + 2) - Real.log ((j : ℝ) + 1) := by
  have hp : (0:ℝ) < j + (1:ℝ) := by positivity
  have ht := one_add_mul_le_pow (show (-2:ℝ) ≤ 1 / (j + (1:ℝ)) by
    exact le_trans (by norm_num : (-2:ℝ) ≤ 0) (by positivity)) (j+1)
  rw [Nat.cast_add, Nat.cast_one, mul_one_div, div_self hp.ne'] at ht
  have hs := Real.log_le_log (by norm_num : (0:ℝ) < 1 + 1) ht
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one, one_add_one_eq_two] at hs
  have he : 1 + 1 / (j + (1:ℝ)) = ((j:ℝ) + 2) / (j + (1:ℝ)) := by
    field_simp
    ring
  rw [he, Real.log_div (by positivity) hp.ne'] at hs
  rw [mul_one_div, div_le_iff₀ hp, mul_comm _ ((j:ℝ)+1)]
  exact hs

theorem sharp_prefix_bound (n : ℕ) :
    (∑ j ∈ range n, 1 / ((j : ℝ) + 1)) ≤ Real.log ((n : ℝ) + 1) / Real.log 2 := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  rw [mul_comm, mul_sum]
  apply (sum_le_sum (s := range n) (fun j _ => reciprocal_log_step j)).trans
  have ht := sum_range_sub (fun j : ℕ => Real.log ((j : ℝ) + 1)) n
  simp only [Nat.cast_zero, zero_add, Real.log_one, sub_zero, Nat.cast_succ,
    add_assoc, one_add_one_eq_two] at ht
  exact ht.le

theorem sharp_prefix_necessary (C : ℝ)
    (hb : ∀ n : ℕ, (∑ j ∈ range n, 1 / ((j : ℝ) + 1)) ≤ C * Real.log ((n : ℝ) + 1)) :
    1 / Real.log 2 ≤ C := by
  apply (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).2
  simpa [one_add_one_eq_two] using hb 1

end BanditRLProof.RL.TabularExploration
