import BanditRLProof.OnlineBudgetLimit

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Decompose the normalized scalar bound and prove convergence along all natural horizons.
-/

open Filter BanditRL.OnlineConvex
open scoped NNReal Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem rate_decomposition (n : ℕ) (hn : 1 < n) (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℝ) :
    unconstrainedRate n U L ε/(U*L*Real.sqrt (n*Real.log n)) =
      Real.sqrt (2*(lambertW (Real.sqrt n*U*L/(5*ε)).toNNReal : ℝ)/Real.log n) - 1/Real.sqrt (Real.log n) +
        (ε - 2*U*L)/(U*L*Real.sqrt (n*Real.log n)) := by
  have pn : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos pn
  unfold unconstrainedRate
  rw [Real.sqrt_mul (Nat.cast_nonneg n),Real.sqrt_div' _ hl.le]
  field_simp
  ring

theorem theorem_5_8_limit (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hle : K₁ ≤ K₂) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => unconstrainedRate n U L (ε n)/(U*L*Real.sqrt (n*Real.log n))) atTop (𝓝 1) := by
  have hw := (bounded_balance_limit U L hU hL ε K₁ K₂ h₁ hle hb).sqrt
  have hlog : Tendsto (fun n : ℕ => Real.sqrt (Real.log n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hs := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hlog
  have ht := (hw.sub hs).add (bounded_remainder U L hU hL ε K₁ K₂ h₁ hle hb)
  rw [Real.sqrt_one,sub_zero,add_zero] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact (rate_decomposition n hn U L hU hL (ε n)).symm

end BanditRL.OnlineLower
