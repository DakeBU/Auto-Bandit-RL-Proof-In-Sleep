import BanditRLProof.OnlineEnsembleGrid

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 90-91.
Normalize the geometric scales and control the logarithmic term.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem grid_min {T : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {c : Fin (gridDepth T + 1) → ℝ} (hc : ∀ i, c i = L * gridRadius R i.val) :
    (∀ i, 0 < c i) ∧ ∀ i, c 0 ≤ c i := by
  have lower (i : ℕ) : R ≤ gridRadius R i := by
    simpa [gridRadius] using mul_le_mul_of_nonneg_left
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := i)) hR.le
  constructor
  · intro i
    rw [hc]
    exact mul_pos hL (hR.trans_le (lower _))
  · intro i
    rw [hc,hc]
    apply mul_le_mul_of_nonneg_left _ hL.le
    simpa [gridRadius] using lower i.val

theorem grid_sum {T : ℕ} {R L : ℝ} (hR : 0 < R) (hL : 0 < L)
    {c : Fin (gridDepth T + 1) → ℝ} (hc : ∀ i, c i = L * gridRadius R i.val) :
    (∑ i, c i) / c 0 = (2:ℝ) ^ (gridDepth T + 1) - 1 := by
  have hg := geom_sum_mul (2:ℝ) (gridDepth T + 1)
  norm_num only [show (2:ℝ)-1=1 by norm_num, mul_one] at hg
  have eq : (∑ i, c i) = L * R * ((2:ℝ) ^ (gridDepth T + 1) - 1) := by
    rw [← hg, ← Fin.sum_univ_eq_sum_range, mul_sum]
    exact sum_congr rfl fun i _ => by rw [hc,gridRadius,mul_assoc]
  rw [eq, hc, gridRadius]
  simp only [Fin.val_zero, pow_zero, mul_one]
  field_simp

theorem grid_log {T : ℕ} (hT : 0 < T) :
    1 ≤ 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1) ∧
    1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1) ≤ 3 + Real.log (Real.sqrt (T : ℝ)) := by
  have h2 : (1:ℝ) ≤ 2 ^ (gridDepth T + 1) - (1:ℝ) := by
    have h := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := gridDepth T)
    rw [pow_succ]
    linarith
  have hs : 0 < Real.sqrt (T : ℝ) := by positivity
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hl := Real.log_le_log (zero_lt_one.trans_le h2)
    (show (2:ℝ) ^ (gridDepth T + 1) - 1 ≤ 4 * Real.sqrt (T:ℝ) by
      linarith only [(grid_height hT).2])
  rw [Real.log_mul (by norm_num) hs.ne'] at hl
  constructor <;> linarith only [hl, h4, Real.log_nonneg h2]

end BanditRL.OnlineEnsemble
