import BanditRLProof.RL.HarmonicLogCost

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79, 80, 84.
Regroup the transition error charges and repair the logarithmic upper bound on their sum.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem tabular_penalty_identity {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K : ℕ) (c L : ℝ) :
    (∑ k ∈ range K, ∑ h ∈ range H, tabularPenalty S H c L (stageVisits x a h k (x k h, a k h))) =
      c * (H : ℝ)^2 * S * L *
        ∑ h ∈ range H, ∑ p, ∑ j ∈ range (stageVisits x a h K p), 1 / ((j : ℝ) + 1) := by
  rw [sum_comm]
  simp only [mul_sum]
  apply sum_congr rfl
  intro h _
  have he := congrArg (fun v : ℝ => c * (H:ℝ)^2 * S * L * v)
    (stage_partition x a h K (fun j => 1 / ((j:ℝ) + 1)))
  simpa only [mul_sum, mul_one_div, tabularPenalty] using he

theorem stage_reciprocal_sum {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h K : ℕ) :
    (∑ p, ∑ j ∈ range (stageVisits x a h K p), 1 / ((j : ℝ) + 1)) ≤
      (S : ℝ) * A * (Real.log ((K : ℝ) + 1) / Real.log 2) := by
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hb (p : Fin S × Fin A) : stageVisits x a h K p ≤ K :=
    pullCount_le_time (fun i => (x i h, a i h)) p K
  have he (p : Fin S × Fin A) :
      Real.log ((stageVisits x a h K p : ℝ) + 1) ≤ Real.log ((K:ℝ) + 1) := by
    apply Real.log_le_log (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr (hb p)) _
  refine le_trans (sum_le_sum fun p _ => (sharp_prefix_bound (stageVisits x a h K p)).trans
    (div_le_div_of_nonneg_right (he p) hl.le)) ?_
  simp

theorem tabular_penalty_sum {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K : ℕ) (c L : ℝ) (hc : 0 ≤ c) (hl : 0 ≤ L) :
    (∑ k ∈ range K, ∑ h ∈ range H, tabularPenalty S H c L (stageVisits x a h k (x k h, a k h))) ≤
      c * (H : ℝ)^3 * (S : ℝ)^2 * A * L * (Real.log ((K : ℝ) + 1) / Real.log 2) := by
  rw [tabular_penalty_identity]
  apply (mul_le_mul_of_nonneg_left
    (sum_le_sum (s := range H) (fun h _ => stage_reciprocal_sum x a h K))
    (by positivity : (0:ℝ) ≤ c * (H:ℝ)^2 * S * L)).trans
  simp only [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end BanditRLProof.RL.TabularExploration
