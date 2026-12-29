import BanditRLProof.OnlineTunedRate

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
The leading term of the upper formula for any budget between fixed positive bounds.
-/

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem horizon_refund (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => ε n/(U*L*Real.sqrt (n*Real.log n))) atTop (𝓝 0) := by
  have ht := rate_scale_top U L hU hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := (0:ℝ))).div_atTop ht)
    ((tendsto_const_nhds (x := K₂)).div_atTop ht) ?_ ?_
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (h₁.le.trans (hb n).1) (by positivity)
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (hb n).2 (by positivity)

theorem horizon_log_fee (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => (Real.log (2*U*L/ε n) - 1)/Real.log n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₂ := h₁.trans_le ((hb 0).1.trans (hb 0).2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_const_nhds (x := Real.log (2*U*L/K₂)-1)).div_atTop ht)
    ((tendsto_const_nhds (x := Real.log (2*U*L/K₁)-1)).div_atTop ht) ?_ ?_
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    apply div_le_div_of_nonneg_right _ (Real.log_pos hn').le
    gcongr 1
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by positivity) (h₁.trans_le (hb n).1) (hb n).2)
  · filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hp := h₁.trans_le (hb n).1
    apply div_le_div_of_nonneg_right _ (Real.log_pos hn').le
    gcongr 1
    exact Real.log_le_log (by positivity)
      (div_le_div_of_nonneg_left (by positivity) h₁ (hb n).1)

theorem tuned_limit (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun n : ℕ => tunedRate n U L (ε n)/(U*L*Real.sqrt (n*Real.log n))) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs : Tendsto (fun n : ℕ => Real.log (Real.log n)/Real.log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ht
  have ha := (tendsto_const_nhds (x := (1:ℝ))).add (horizon_refund U L hU hL ε K₁ K₂ h₁ hb)
  have hx := (ha.sub (hs.div_const 2)).add (horizon_log_fee U L hU hL ε K₁ K₂ h₁ hb)
  rw [add_zero,zero_div,sub_zero,add_zero] at hx
  apply hx.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  exact (tuned_ratio n hn U L (ε n) hU hL).symm

end BanditRL.OnlineLower
