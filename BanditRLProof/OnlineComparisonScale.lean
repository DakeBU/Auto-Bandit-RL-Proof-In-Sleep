import BanditRLProof.OnlineComparisonLog

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Transfer a scalar limit between two explicit positive scales on a tail.
-/

open Filter
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem comparison_quotient (n : ℕ) (hn : 1 < n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) :
    comparisonScale n U L ε / (U*L*Real.sqrt (n*Real.log n)) =
      Real.sqrt ((2*Real.log (Real.sqrt n*U*L/(5*ε))/Real.log n)/2) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  unfold comparisonScale
  rw [Real.sqrt_mul hp.le, Real.sqrt_mul hp.le,
    show (2*Real.log (Real.sqrt n*U*L/(5*ε))/Real.log n)/2 =
      Real.log (Real.sqrt n*U*L/(5*ε))/Real.log n by ring,
    Real.sqrt_div' _ hl.le]
  field_simp

theorem comparison_limit (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => comparisonScale n U L (ε n) / (U*L*Real.sqrt (n*Real.log n)))
      atTop (𝓝 (Real.sqrt (1/2))) := by
  have h := ((comparison_log_limit U L hU hL ε K₁ K₂ h₁ hb).div_const 2).sqrt
  apply h.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact (comparison_quotient n hn U L (ε n) hU hL).symm

theorem rescale_comparison (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂)
    (F : ℕ → ℝ) (c : ℝ)
    (h : Tendsto (fun n : ℕ => F n / (U*L*Real.sqrt (n*Real.log n))) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ => F n / comparisonScale n U L (ε n)) atTop (𝓝 (c*Real.sqrt 2)) := by
  have hs := comparison_limit U L hU hL ε K₁ K₂ h₁ hb
  have hv := h.div hs (by positivity : Real.sqrt (1/2) ≠ 0)
  rw [Real.sqrt_div (by norm_num : (0:ℝ) ≤ 1), Real.sqrt_one, one_div, div_inv_eq_mul] at hv
  apply hv.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  exact div_div_div_cancel_right₀ (by positivity : U*L*Real.sqrt (n*Real.log n) ≠ 0) _ _

end BanditRL.OnlineLower
