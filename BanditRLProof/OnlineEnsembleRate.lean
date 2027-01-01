import BanditRLProof.OnlineEnsembleScales

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 90-91.
Combine the controller bound with a supplied projected comparison bound.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem grid_rate {T : ℕ} (hT : 0 < T) {R L a : ℝ} (hR : 0 < R) (hL : 0 < L)
    {c : Fin (gridDepth T + 1) → ℝ} (hc : ∀ i, c i = L * gridRadius R i.val)
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1)) :
    scaleRate T (1 + Real.log ((∑ i, c i) / c 0)) =
      Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ)) := by
  have ha1 : 1 ≤ a := by rw [ha]; exact (grid_log hT).1
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr (zero_lt_one.trans_le ha1)
  rw [grid_sum hR hL hc, ← ha, scaleRate]
  field_simp

theorem grid_control {T : ℕ} (hT : 0 < T) {R L a : ℝ} (hR : 0 < R) (hL : 0 < L)
    {c : Fin (gridDepth T + 1) → ℝ} (hc : ∀ i, c i = L * gridRadius R i.val)
    {z p : ℕ → Fin (gridDepth T + 1) → ℝ} (hp : p 0 = scaleSeed c 0)
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1))
    (run : scalePlay (Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ))) c z p T)
    (j : Fin (gridDepth T + 1)) :
    (∑ t ∈ range T, ((∑ i, z t i * p t i) - z t j)) ≤
      2 * c j * Real.sqrt ((T : ℝ) * a) + 5 * c j * a := by
  rw [← grid_rate hT hR hL hc ha] at run
  have h := scale_tuned_regret 0 (grid_min hR hL hc).2 hp run j
  rw [grid_sum hR hL hc, ← ha] at h
  exact h

theorem grid_join {T : ℕ} (hT : 0 < T) {a b M : ℝ} (hb : 0 ≤ b) (hM : b ≤ M)
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1)) :
    2 * b * Real.sqrt ((T : ℝ) * a) + 5 * b * a + b * Real.sqrt (T : ℝ) ≤
      M * (Real.sqrt (T : ℝ) * (1 + 2 * Real.sqrt (3 + Real.log (Real.sqrt (T : ℝ)))) +
        15 + 5 * Real.log (Real.sqrt (T : ℝ))) := by
  have ha1 : 1 ≤ a := by rw [ha]; exact (grid_log hT).1
  have ha2 : a ≤ 3 + Real.log (Real.sqrt (T:ℝ)) := by rw [ha]; exact (grid_log hT).2
  have ha0 : 0 ≤ a := zero_le_one.trans ha1
  have ht : 0 ≤ Real.sqrt (T:ℝ) := Real.sqrt_nonneg _
  rw [Real.sqrt_mul (by positivity)]
  calc
    _ = b * (2 * Real.sqrt (T:ℝ) * Real.sqrt a + 5 * a + Real.sqrt (T:ℝ)) := by ring
    _ ≤ M * (2 * Real.sqrt (T:ℝ) * Real.sqrt a + 5 * a + Real.sqrt (T:ℝ)) :=
      mul_le_mul_of_nonneg_right hM (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (hb.trans hM)
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha2) ht
      linarith only [h, ha2]

theorem grid_finish {T : ℕ} (hT : 0 < T) {R L a : ℝ} (hR : 0 < R) (hL : 0 < L)
    {c : Fin (gridDepth T + 1) → ℝ} (hc : ∀ i, c i = L * gridRadius R i.val)
    {z p : ℕ → Fin (gridDepth T + 1) → ℝ} (hp : p 0 = scaleSeed c 0)
    (ha : a = 1 + Real.log ((2:ℝ) ^ (gridDepth T + 1) - 1))
    (run : scalePlay (Real.sqrt a / (5 * Real.sqrt a + Real.sqrt (T : ℝ))) c z p T)
    {D G : ℝ} (hD : D ≤ R * Real.sqrt (T : ℝ))
    (hG : ∀ j : Fin (gridDepth T + 1), D ≤ gridRadius R j.val →
      G ≤ (∑ t ∈ range T, ((∑ i, z t i * p t i) - z t j)) + c j * Real.sqrt (T : ℝ)) :
    G ≤ max (2 * D) R * L *
      (Real.sqrt (T : ℝ) * (1 + 2 * Real.sqrt (3 + Real.log (Real.sqrt (T : ℝ)))) +
        15 + 5 * Real.log (Real.sqrt (T : ℝ))) := by
  obtain ⟨j,hj,hu⟩ := grid_cover hT hR hD
  have hm : c j ≤ max (2 * D) R * L := by
    rw [hc, mul_comm L]
    exact mul_le_mul_of_nonneg_right hu hL.le
  have hb := (grid_min hR hL hc).1 j
  exact (hG j hj).trans ((add_le_add
    (grid_control hT hR hL hc hp ha run j) (le_refl (c j * Real.sqrt (T:ℝ)))).trans (grid_join hT hb.le hm ha))

end BanditRL.OnlineEnsemble
