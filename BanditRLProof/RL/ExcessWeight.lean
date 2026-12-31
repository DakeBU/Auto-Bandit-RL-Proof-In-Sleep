import BanditRLProof.RL.GapRecursion

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, p. 83.
Identify the exact coefficient of a later cost and bound it throughout the horizon.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def excessPower (H j : ℕ) : ℝ := (1 + (H:ℝ)⁻¹)^j - 1

theorem excess_increment (H j : ℕ) :
    excessPower H j * (1 + (H:ℝ)⁻¹) + (H:ℝ)⁻¹ = excessPower H (j+1) := by
  unfold excessPower
  rw [pow_succ]
  ring

theorem excess_series (H j : ℕ) :
    excessPower H j = (H:ℝ)⁻¹ * ∑ i ∈ range j, (1 + (H:ℝ)⁻¹)^i := by
  have h := geom_sum_mul (1 + (H:ℝ)⁻¹) j
  rw [add_sub_cancel_left,mul_comm] at h
  exact h.symm

theorem excess_horizon (H j : ℕ) (hH : 0 < H) (hj : j ≤ H) :
    excessPower H j ∈ Set.Icc 0 (Real.exp 1 - 1) := by
  constructor
  · rw [excess_series]
    apply mul_nonneg (by positivity)
    exact sum_nonneg fun i _ => pow_nonneg (by positivity) i
  · exact sub_le_sub (horizon_power H j hH hj) le_rfl

end BanditRLProof.RL.TabularExploration
