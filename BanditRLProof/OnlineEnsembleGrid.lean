import BanditRLProof.OnlineScaledTuning
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 90-91.
Find one radius that contains the comparator without exceeding the required factor.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy

noncomputable section

namespace BanditRL.OnlineEnsemble

def gridDepth (T : ℕ) : ℕ := ⌈Real.logb 2 (Real.sqrt (T : ℝ))⌉₊

def gridRadius (R : ℝ) (i : ℕ) : ℝ := R * 2 ^ i

theorem grid_round {s : ℝ} (hs : 1 ≤ s) :
    s ≤ (2:ℝ) ^ ⌈Real.logb 2 s⌉₊ ∧ (2:ℝ) ^ ⌈Real.logb 2 s⌉₊ < 2 * s := by
  have ht : (1:ℝ) < 2 := by norm_num
  have hp : 0 < s := lt_of_lt_of_le zero_lt_one hs
  constructor
  · rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow ht hp]
    apply Nat.le_ceil
  · have h := Real.rpow_lt_rpow_of_exponent_lt ht
      (Nat.ceil_lt_add_one (Real.logb_nonneg ht hs))
    rw [Real.rpow_natCast, Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
      Real.rpow_logb (by norm_num) (by norm_num) hp, mul_comm s] at h
    exact h

theorem grid_height {T : ℕ} (hT : 0 < T) :
    Real.sqrt (T : ℝ) ≤ (2:ℝ) ^ gridDepth T ∧
    (2:ℝ) ^ (gridDepth T + 1) < 4 * Real.sqrt (T : ℝ) := by
  have ht : 1 ≤ Real.sqrt (T : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hT)
  obtain ⟨h,k⟩ := grid_round ht
  unfold gridDepth
  exact ⟨h, by rw [pow_succ]; linarith only [k]⟩

theorem grid_cover {T : ℕ} (hT : 0 < T) {R D : ℝ} (hR : 0 < R)
    (hD : D ≤ R * Real.sqrt (T : ℝ)) :
    ∃ j : Fin (gridDepth T + 1), D ≤ gridRadius R j.val ∧ gridRadius R j.val ≤ max (2 * D) R := by
  by_cases h : D ≤ R
  · exact ⟨0, by simpa [gridRadius] using h, by simp [gridRadius]⟩
  have hs : 1 ≤ D / R := (one_le_div hR).mpr (le_of_not_ge h)
  have ht : D / R ≤ Real.sqrt (T : ℝ) := (div_le_iff₀ hR).mpr (by rwa [mul_comm])
  have hj : ⌈Real.logb 2 (D / R)⌉₊ ≤ gridDepth T :=
    Nat.ceil_mono ((Real.logb_le_logb (by norm_num : (1:ℝ) < 2) (zero_lt_one.trans_le hs)
      (zero_lt_one.trans_le (Real.one_le_sqrt.mpr (by exact_mod_cast hT)))).mpr ht)
  obtain ⟨ha,hb⟩ := grid_round hs
  refine ⟨⟨_,Nat.lt_succ_of_le hj⟩, ?_, ?_⟩
  · simpa [gridRadius,mul_comm R] using (div_le_iff₀ hR).mp ha
  · apply le_trans _ (le_max_left _ _)
    have hk := mul_le_mul_of_nonneg_left hb.le hR.le
    rw [mul_left_comm R (2:ℝ), mul_div_cancel₀ _ hR.ne'] at hk
    exact hk

end BanditRL.OnlineEnsemble
