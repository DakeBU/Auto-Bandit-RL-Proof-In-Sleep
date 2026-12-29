import BanditRLProof.OnlineTunedLimit
import BanditRLProof.OnlineRateLimit
import Mathlib.Tactic

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Relate the logarithm of the Lambert argument to half the logarithm of time.
-/

open Filter
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

def comparisonScale (n : ℕ) (U L ε : ℝ) : ℝ :=
  U*L*Real.sqrt (n*Real.log (Real.sqrt n*U*L/(5*ε)))

theorem comparison_log (n : ℕ) (hn : 1 < n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε) :
    2*Real.log (Real.sqrt n*U*L/(5*ε))/Real.log n =
      1 + 2*((Real.log (2*U*L/ε)-1)/Real.log n) + (2*(1-Real.log 10))/Real.log n := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  have h₁ : Real.sqrt n*U*L/(5*ε) = Real.sqrt n*(2*U*L/ε)/10 := by ring
  rw [h₁, Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt hp.le]
  field_simp
  ring

theorem comparison_log_limit (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => 2*Real.log (Real.sqrt n*U*L/(5*ε n))/Real.log n)
      atTop (𝓝 1) := by
  have hl : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hx := (horizon_log_fee U L hU hL ε K₁ K₂ h₁ hb).const_mul 2
  have hc := (tendsto_const_nhds (x := (2*(1-Real.log 10)))).div_atTop hl
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add hx).add hc
  rw [mul_zero,add_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact (comparison_log n hn U L (ε n) hU hL (h₁.trans_le (hb n).1)).symm

theorem comparison_positive (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    ∀ᶠ n : ℕ in atTop, 1 < Real.sqrt n*U*L/(5*ε n) ∧ 0 < comparisonScale n U L (ε n) := by
  have h := comparison_log_limit U L hU hL ε K₁ K₂ h₁ hb
  filter_upwards [eventually_gt_atTop (1:ℕ), h.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < 1))] with n hn hx
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hp := zero_lt_one.trans hn'
  have hl := Real.log_pos hn'
  have he := h₁.trans_le (hb n).1
  have hz : 0 < Real.log (Real.sqrt n*U*L/(5*ε n)) := by
    change 0 < 2*Real.log (Real.sqrt n*U*L/(5*ε n))/Real.log n at hx
    have hy := (lt_div_iff₀ hl).mp hx
    linarith
  refine ⟨(Real.log_pos_iff (by positivity)).mp hz, ?_⟩
  unfold comparisonScale
  positivity

end BanditRL.OnlineLower
