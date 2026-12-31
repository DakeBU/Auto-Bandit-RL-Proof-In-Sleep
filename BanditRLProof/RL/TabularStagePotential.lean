import BanditRLProof.RL.StageReindex

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79.
Sum over pairs and stages to prove the pathwise bound in Lemma 6.6.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem stage_total {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) : (∑ p, stageVisits x a h k p) = k := by
  exact finset_sum_pullCount_eq_time (fun i => (x i h, a i h)) k

theorem stage_cauchy {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) :
    (∑ p, Real.sqrt (stageVisits x a h k p)) ≤ Real.sqrt ((S:ℝ) * A * k) := by
  have hc := Real.sum_sqrt_mul_sqrt_le (univ : Finset (Fin S × Fin A))
    (fun _ => zero_le_one) (fun p => Nat.cast_nonneg (α := ℝ) (stageVisits x a h k p))
  simpa [← Nat.cast_sum, stage_total, Real.sqrt_mul] using hc

theorem stage_potential {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) :
    (∑ i ∈ range k, 1 / Real.sqrt ((stageVisits x a h i (x i h, a i h) : ℝ) + 1)) ≤
      2 * Real.sqrt ((S:ℝ) * A * k) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (stage_cauchy x a h k) (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  have hb := sum_le_sum (s := univ) (fun p _ => stage_pair_bound x a h k p)
  rw [sum_comm] at hb
  simpa using hb

theorem lemma_6_6 {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K : ℕ) :
    (∑ k ∈ range K, ∑ h ∈ range H,
      1 / Real.sqrt ((stageVisits x a h k (x k h, a k h) : ℝ) + 1)) ≤
        2 * H * Real.sqrt ((S:ℝ) * A * K) := by
  rw [sum_comm]
  refine (sum_le_sum fun h _ => stage_potential x a h K).trans ?_
  simp only [sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end BanditRLProof.RL.TabularExploration
