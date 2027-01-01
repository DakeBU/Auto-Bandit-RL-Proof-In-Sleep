import BanditRLProof.OnlineEvenScale

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Use one fixed budget in the shorter game to handle oscillation in the original budget.
-/

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem shorter_even_value_limit (U L K : ℝ) (hU : 0 < U) (hL : 0 < L) (hK : 0 < K) :
    Tendsto (fun n : ℕ => scalarValue (2*(n/2)) U L K /
      (U*L*Real.sqrt ((n : ℝ)*Real.log n))) atTop (𝓝 1) := by
  have hx := (scalar_value_limit U L hU hL (fun _ => K) K K hK
    (fun _ => ⟨le_rfl,le_rfl⟩)).comp (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0))
  have ht := hx.mul (prefix_scale_ratio _ even_length_ratio)
  rw [one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (2:ℕ)] with n hn
  have hm : (1:ℝ) < (↑(2*(n/2) : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 2*(n/2) by omega)
  have ha := zero_lt_one.trans hm
  have hl := Real.log_pos hm
  have hr : 0 < Real.sqrt ((↑(2*(n/2) : ℕ) : ℝ)*Real.log (2*(n/2) : ℕ)) := by positivity
  simp only [Function.comp_apply]
  rw [← mul_div_assoc, ← div_div, div_mul_cancel₀ _ hr.ne', div_div]

theorem scalar_value_all (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => scalarValue n U L (ε n) /
      (U*L*Real.sqrt ((n : ℝ)*Real.log n))) atTop (𝓝 1) := by
  have h₂ := h₁.trans_le ((hb 0).1.trans (hb 0).2)
  have ha : ∀ᶠ n : ℕ in atTop, scalarValue (2*(n/2)) U L K₂ ≤ scalarValue n U L (ε n) ∧
      scalarValue n U L (ε n) ≤ tunedRate n U L (ε n) := by
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    exact shorter_value_bounds _ n (by omega) hn U L _ _ hU hL (h₁.trans_le (hb n).1) (hb n).2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (shorter_even_value_limit U L K₂ hU hL h₂)
    (tuned_limit U L hU hL ε K₁ K₂ h₁ hb) ?_ ?_
  · filter_upwards [ha] with n h
    exact div_le_div_of_nonneg_right h.1 (by positivity)
  · filter_upwards [ha] with n h
    exact div_le_div_of_nonneg_right h.2 (by positivity)

theorem scalar_value_all_rescaled (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => scalarValue n U L (ε n) / comparisonScale n U L (ε n))
      atTop (𝓝 (Real.sqrt 2)) := by
  simpa only [one_mul] using rescale_comparison U L hU hL ε K₁ K₂ h₁ hb _ 1
    (scalar_value_all U L hU hL ε K₁ K₂ h₁ hb)

end BanditRL.OnlineLower
