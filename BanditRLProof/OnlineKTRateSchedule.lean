import BanditRLProof.OnlineKTRateRules

/-! The radius is one. The potential estimate uses the diameter bound two. -/

namespace BanditRL.OnlineKTRate
open Finset

theorem eta_pos {L : ℝ} (h : 0 < L) (n : ℕ) : 0 < eta L n := by
  unfold eta
  positivity

theorem eta_anti {L : ℝ} (h : 0 < L) (t : ℕ) : eta L (t+1) ≤ eta L t := by
  unfold eta
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.sqrt_le_sqrt
  push_cast
  linarith

theorem eta_sum {L : ℝ} (h : 0 < L) (T : ℕ) :
    (∑ t ∈ range T, eta L t / 2 * L^2) ≤ L / 2 * Real.sqrt (2 * (T : ℝ)) := by
  have hs : (∑ t ∈ range T, 1 / Real.sqrt ((t:ℝ)+1)) ≤ 2 * Real.sqrt T := by
    simpa using BanditRL.OnlineAdaptiveEnergy.sum_div_sqrt_prefix (fun _ => 1) T
      (fun _ _ => zero_le_one)
  calc
    _ = L * Real.sqrt 2 / 4 * (∑ t ∈ range T, 1 / Real.sqrt ((t:ℝ)+1)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      unfold eta
      have hp : 0 < Real.sqrt ((i:ℝ)+1) := by positivity
      field_simp
      ring
    _ ≤ L * Real.sqrt 2 / 4 * (2 * Real.sqrt T) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = _ := by rw [Real.sqrt_mul (by norm_num)]; ring

theorem diameter_term {L : ℝ} (h : 0 < L) (T : ℕ) (ht : 0 < T) :
    2^2 / (2 * eta L (T-1)) = 2 * L * Real.sqrt (2 * (T:ℝ)) := by
  have eq : ((T-1 : ℕ) : ℝ) + 1 = T := by
    exact_mod_cast Nat.sub_add_cancel ht
  unfold eta
  rw [eq,Real.sqrt_mul (by norm_num)]
  have h2 := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have hp : (0:ℝ) < T := by exact_mod_cast ht
  field_simp
  nlinarith

end BanditRL.OnlineKTRate
