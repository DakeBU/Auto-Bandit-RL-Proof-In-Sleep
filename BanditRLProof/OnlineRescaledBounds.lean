import BanditRLProof.OnlineComparisonScale

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Compare the two expressions without a claim about realized regret.
-/

open Filter
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem lower_rescaled (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => unconstrainedRate n U L (ε n) / comparisonScale n U L (ε n))
      atTop (𝓝 (Real.sqrt 2)) := by
  have h := theorem_5_8_limit U L hU hL ε K₁ K₂ h₁ ((hb 0).1.trans (hb 0).2) hb
  simpa only [one_mul] using rescale_comparison U L hU hL ε K₁ K₂ h₁ hb _ 1 h

theorem upper_rescaled (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => tunedRate n U L (ε n) / comparisonScale n U L (ε n))
      atTop (𝓝 (Real.sqrt 2)) := by
  simpa only [one_mul] using rescale_comparison U L hU hL ε K₁ K₂ h₁ hb _ 1
    (tuned_limit U L hU hL ε K₁ K₂ h₁ hb)

theorem bound_ratio (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => unconstrainedRate n U L (ε n) / tunedRate n U L (ε n))
      atTop (𝓝 1) := by
  have hf := theorem_5_8_limit U L hU hL ε K₁ K₂ h₁ ((hb 0).1.trans (hb 0).2) hb
  have h := hf.div (tuned_limit U L hU hL ε K₁ K₂ h₁ hb) one_ne_zero
  rw [div_one] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  exact div_div_div_cancel_right₀ (by positivity : U*L*Real.sqrt (n*Real.log n) ≠ 0) _ _

end BanditRL.OnlineLower
