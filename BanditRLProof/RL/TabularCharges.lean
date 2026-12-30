import BanditRLProof.RL.TabularBonus

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79, 80, 84.
Sum the doubled bonus along a path while keeping the log factor used by the algorithm.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem double_bonus_le (H h : ℕ) (L : ℝ) (n : ℕ) (hl : 0 ≤ L) :
    2 * tabularBonus H h L n ≤
      4 * H * Real.sqrt L * (1 / Real.sqrt ((n : ℝ) + 1)) := by
  unfold tabularBonus
  apply (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [Real.sqrt_div hl]
  exact le_of_eq (by ring)

theorem tabular_bonus_sum {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K : ℕ) (L : ℝ) (hl : 0 ≤ L) :
    (∑ k ∈ range K, ∑ h ∈ range H, 2 * tabularBonus H h L
      (stageVisits x a h k (x k h, a k h))) ≤
      8 * (H : ℝ)^2 * Real.sqrt ((S : ℝ) * A * K * L) := by
  refine le_trans (sum_le_sum fun k _ => sum_le_sum fun h _ =>
    double_bonus_le H h L (stageVisits x a h k (x k h, a k h)) hl) ?_
  simp only [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (lemma_6_6 x a H K)
    (by positivity : (0 : ℝ) ≤ 4 * H * Real.sqrt L)).trans
  rw [Real.sqrt_mul (by positivity : (0:ℝ) ≤ S * (A:ℝ) * K)]
  exact le_of_eq (by ring)

theorem refined_bonus_sum {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K : ℕ) (δ : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K)
    (hd : 0 < δ) (hu : δ < 1) :
    (∑ k ∈ range K, ∑ h ∈ range H, 2 * tabularBonus H h (tabularLog S A H K δ)
      (stageVisits x a h k (x k h, a k h))) ≤
      8 * (H : ℝ)^2 * Real.sqrt ((S : ℝ) * A * K * Real.log (2 * (S : ℝ)^2 * A * H * K / δ)) := by
  obtain ⟨hlo, hhi⟩ := tabular_log_range S A H K δ hS hA hH hK hd hu
  have hpos := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hlo
  apply (tabular_bonus_sum x a H K _ hpos).trans
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hhi (by positivity))) (by positivity)

end BanditRLProof.RL.TabularExploration
