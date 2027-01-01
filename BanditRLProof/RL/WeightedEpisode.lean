import BanditRLProof.RL.GreedyEpisode
import BanditRLProof.RL.TabularHarmonic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 82-83.
Bound finite powers and their sums, then scale one step of the recursion.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem horizon_power (H m : ℕ) (hH : 0 < H) (hm : m ≤ H) :
    (1 + (H:ℝ)⁻¹)^m ≤ Real.exp 1 := by
  have hpos : (0:ℝ) < H := by exact_mod_cast hH
  calc
    _ ≤ (1 + (H:ℝ)⁻¹)^H := pow_le_pow_right₀ (by exact le_add_of_nonneg_right (by positivity)) hm
    _ ≤ Real.exp ((H:ℝ)⁻¹)^H :=
      pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ((H:ℝ)⁻¹)]) H
    _ = _ := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hpos.ne']

theorem power_cost_sum (H T : ℕ) (hH : 0 < H) (hT : T ≤ H)
    (a : ℕ → ℝ) (ha : ∀ j < T, 0 ≤ a j) :
    (∑ j ∈ range T, (1 + (H:ℝ)⁻¹)^j * a j) ≤ Real.exp 1 * ∑ j ∈ range T, a j := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
    (horizon_power H j hH ((mem_range.mp hj).le.trans hT)) (ha j (mem_range.mp hj))

theorem scaled_step {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (u : ℝ) (hu : 0 ≤ u) (j : ℕ) (s : Fin S)
    (hs : v j s ≤ c j (s,π j s) + u * ∫ z, v (j+1) z ∂M.P j (s,π j s)) :
    u^j * v j s ≤ u^j * c j (s,π j s) + ∫ z, u^(j+1) * v (j+1) z ∂M.P j (s,π j s) := by
  rw [integral_const_mul, pow_succ, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left hs (pow_nonneg hu _)

end BanditRLProof.RL.TabularExploration
