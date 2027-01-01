import BanditRLProof.RL.RefinedEvent

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80, 84.
Sum bonuses and remainders on every realized path using the corrected harmonic estimate.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def refinedScale (S A H K : ℕ) (δ : ℝ) : ℝ :=
  (H:ℝ)^2 * Real.sqrt ((S:ℝ) * A * K * refinedLog S A H K δ) +
    (H:ℝ)^3 * (S:ℝ)^2 * A * refinedLog S A H K δ * Real.log ((K:ℝ) + 1)

theorem refined_price_nonneg {S A : ℕ} (H K : ℕ) (δ : ℝ)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (k j : ℕ) (hj : j < H) (p : Fin S × Fin A) :
    0 ≤ refinedPrice H K δ x a k j p := by
  exact add_nonneg (mul_nonneg (by norm_num)
    (tabular_bonus_range H j (tabularLog S A H K δ) _ hj.le).1)
    (penalty_nonnegative S A H K δ 10 (Fin.pos p.1) (Fin.pos p.2) hH hK hd hu (by norm_num) _)

theorem refined_coefficient (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    8 * u + 10 * v / Real.log 2 ≤ 16 * (u + v) := by
  have hl := Real.log_two_gt_d9
  have hb : (10:ℝ) / Real.log 2 ≤ 16 :=
    (div_le_iff₀ (by linarith only [hl])).mpr (by linarith only [hl])
  have hm := mul_le_mul_of_nonneg_right hb hv
  rw [div_mul_eq_mul_div] at hm
  linarith only [hu,hm]

theorem refined_path_cost {S A : ℕ} (H K : ℕ) (δ : ℝ)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    (∑ k ∈ range K, ∑ h ∈ range H, refinedPrice H K δ x a k h (x k h,a k h)) ≤
      16 * refinedScale S A H K δ := by
  have hS := Fin.pos (x 0 0)
  have hA := Fin.pos (a 0 0)
  let L := refinedLog S A H K δ
  have hl : 0 ≤ L := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans
    (refined_budget S A H K δ hS hA hH hK hd hu).2.2.2
  have hk : 0 ≤ Real.log ((K:ℝ)+1) := Real.log_nonneg (by simp)
  have hb := refined_bonus_sum x a H K δ hS hA hH hK hd hu
  have hc := tabular_penalty_sum x a H K 10 L (by norm_num) hl
  let u := (H:ℝ)^2 * Real.sqrt ((S:ℝ) * A * K * L)
  let v := (H:ℝ)^3 * (S:ℝ)^2 * A * L * Real.log ((K:ℝ) + 1)
  simp only [refinedPrice,refinedCost,sum_add_distrib]
  refine (add_le_add hb hc).trans (le_trans ?_ (refined_coefficient u v
    (by unfold u; positivity) (by unfold v; positivity)))
  apply le_of_eq
  unfold u v L refinedLog
  ring

end BanditRLProof.RL.TabularExploration
