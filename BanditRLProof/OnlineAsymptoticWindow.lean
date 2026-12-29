import BanditRLProof.OnlineRescaledBounds
import Mathlib.Tactic

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
The lower witness window is automatic for all sufficiently large horizons.
-/

open Filter BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem window_rate (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => 2*biasLevel n U L (ε n)/Real.log n) atTop (𝓝 1) := by
  have hx := bounded_balance_limit (5*Real.sqrt (Real.exp 1)*U/8) L (by positivity) hL ε
    K₁ K₂ h₁ ((hb 0).1.trans (hb 0).2) hb
  apply hx.congr'
  filter_upwards with n
  unfold biasLevel
  rw [Real.sqrt_mul (Real.exp_pos 1).le,
    show Real.sqrt n*(5*Real.sqrt (Real.exp 1)*U/8)*L/(5*ε n) =
      Real.sqrt (Real.exp 1)*Real.sqrt n*U*L/(8*ε n) by ring]

theorem window_relative (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => 2*biasLevel n U L (ε n)/Real.sqrt n) atTop (𝓝 0) := by
  have hx : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun n : ℕ => Real.log (Real.sqrt n)/Real.sqrt n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hx
  have ht := (window_rate U L hU hL ε K₁ K₂ h₁ hb).mul (hq.const_mul 2)
  rw [mul_zero,mul_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  rw [Real.log_sqrt hp.le]
  field_simp

theorem eventually_window (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    ∀ᶠ n : ℕ in atTop, 1 ≤ biasLevel n U L (ε n) ∧ biasLevel n U L (ε n) ≤ Real.sqrt n/2 := by
  have hq := (window_rate U L hU hL ε K₁ K₂ h₁ hb).eventually
    (Ioi_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))
  have ht := (window_relative U L hU hL ε K₁ K₂ h₁ hb).eventually
    (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hq, ht, hl.eventually (eventually_gt_atTop 4),
    eventually_gt_atTop (0:ℕ)] with n hq' ht' hl' hn
  change (1:ℝ)/2 < 2*biasLevel n U L (ε n)/Real.log n at hq'
  change 2*biasLevel n U L (ε n)/Real.sqrt n < 1 at ht'
  change 4 < Real.log n at hl'
  have hlo := (lt_div_iff₀ (by linarith : 0 < Real.log n)).mp hq'
  have hhi := (div_lt_iff₀ (by positivity : 0 < Real.sqrt n)).mp ht'
  constructor <;> linarith

end BanditRL.OnlineLower
