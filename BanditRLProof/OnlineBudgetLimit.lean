import BanditRLProof.OnlinePenaltyLimit

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Use the two uniform bounds on the budget to control both the Lambert W term and the additive remainder.
-/

open Filter BanditRL.OnlineConvex
open scoped NNReal Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem bounded_balance_limit (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hle : K₁ ≤ K₂) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => 2*(lambertW (Real.sqrt n*U*L/(5*ε n)).toNNReal : ℝ)/Real.log n) atTop (𝓝 1) := by
  have h₂ := h₁.trans_le hle
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (penalty_limit (U*L/(5*K₂)) (by positivity))
    (penalty_limit (U*L/(5*K₁)) (by positivity)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hp := h₁.trans_le (hb n).1
    have hb' := div_le_div_of_nonneg_left (show 0 ≤ U*L by positivity)
      (by positivity : 0 < 5*ε n) (mul_le_mul_of_nonneg_left (hb n).2 (by norm_num))
    simpa only [normalizedPenalty,← mul_div_assoc,← mul_assoc] using penalty_order n hn _ _ hb'
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hb' := div_le_div_of_nonneg_left (show 0 ≤ U*L by positivity)
      (by positivity : 0 < 5*K₁) (mul_le_mul_of_nonneg_left (hb n).1 (by norm_num))
    simpa only [normalizedPenalty,← mul_div_assoc,← mul_assoc] using penalty_order n hn _ _ hb'

theorem rate_scale_top (U L : ℝ) (hU : 0 < U) (hL : 0 < L) :
    Tendsto (fun n : ℕ => U*L*Real.sqrt (n*Real.log n)) atTop atTop := by
  have ht : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  exact (Real.tendsto_sqrt_atTop.comp
    (ht.atTop_mul_atTop₀ (Real.tendsto_log_atTop.comp ht))).const_mul_atTop (mul_pos hU hL)

theorem bounded_remainder (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hle : K₁ ≤ K₂) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => (ε n - 2*U*L)/(U*L*Real.sqrt (n*Real.log n))) atTop (𝓝 0) := by
  have ht := rate_scale_top U L hU hL
  have lo := tendsto_const_nhds (f := atTop (α := ℕ)) (x := -2*U*L)
  have hi := tendsto_const_nhds (f := atTop (α := ℕ)) (x := 2*K₂)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lo.div_atTop ht) (hi.div_atTop ht) ?_ ?_
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [(hb n).1]
  · filter_upwards with n
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith [(hb n).2,mul_pos hU hL]

end BanditRL.OnlineLower
