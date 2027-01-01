import BanditRLProof.OnlineScalarCeilings

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
The known-horizon value on the even subsequence for a prescribed comparator magnitude.
-/

open Filter BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

theorem eventually_sandwich (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    ∀ᶠ n : ℕ in atTop, Even n →
      unconstrainedRate n U L (ε n) ≤ scalarValue n U L (ε n) ∧
        scalarValue n U L (ε n) ≤ tunedRate n U L (ε n) := by
  filter_upwards [eventually_window U L hU hL ε K₁ K₂ h₁ hb, eventually_gt_atTop (1:ℕ)] with n hw hn
  intro hev
  exact scalar_sandwich n hn hev U L (ε n) hU hL (h₁.trans_le (hb n).1) hw.1 hw.2

theorem scalar_value_limit (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun m : ℕ => scalarValue (2*m) U L (ε (2*m)) /
      (U*L*Real.sqrt (((2*m : ℕ) : ℝ)*Real.log (2*m : ℕ)))) atTop (𝓝 1) := by
  have heven : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop.2 (fun k => eventually_atTop.2 ⟨k, fun m h => by omega⟩)
  have h := heven.eventually (eventually_sandwich U L hU hL ε K₁ K₂ h₁ hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((theorem_5_8_limit U L hU hL ε K₁ K₂ h₁ ((hb 0).1.trans (hb 0).2) hb).comp heven)
    ((tuned_limit U L hU hL ε K₁ K₂ h₁ hb).comp heven) ?_ ?_
  · filter_upwards [h] with m hm
    exact div_le_div_of_nonneg_right (hm (show Even (2*m) from ⟨m, two_mul m⟩)).1 (by positivity)
  · filter_upwards [h] with m hm
    exact div_le_div_of_nonneg_right (hm (show Even (2*m) from ⟨m, two_mul m⟩)).2 (by positivity)

theorem scalar_value_rescaled (U L : ℝ) (hU : 0 < U) (hL : 0 < L) (ε : ℕ → ℝ)
    (K₁ K₂ : ℝ) (h₁ : 0 < K₁) (hb : ∀ n, K₁ ≤ ε n ∧ ε n ≤ K₂) :
    Tendsto (fun m : ℕ => scalarValue (2*m) U L (ε (2*m)) /
      comparisonScale (2*m) U L (ε (2*m))) atTop (𝓝 (Real.sqrt 2)) := by
  have heven : Tendsto (fun m : ℕ => 2*m) atTop atTop :=
    tendsto_atTop.2 (fun k => eventually_atTop.2 ⟨k, fun m h => by omega⟩)
  have h := heven.eventually (eventually_sandwich U L hU hL ε K₁ K₂ h₁ hb)
  have hpos := heven.eventually (comparison_positive U L hU hL ε K₁ K₂ h₁ hb)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((lower_rescaled U L hU hL ε K₁ K₂ h₁ hb).comp heven)
    ((upper_rescaled U L hU hL ε K₁ K₂ h₁ hb).comp heven) ?_ ?_
  · filter_upwards [h,hpos] with m hm hp
    exact div_le_div_of_nonneg_right (hm (show Even (2*m) from ⟨m, two_mul m⟩)).1 hp.2.le
  · filter_upwards [h,hpos] with m hm hp
    exact div_le_div_of_nonneg_right (hm (show Even (2*m) from ⟨m, two_mul m⟩)).2 hp.2.le

end BanditRL.OnlineLower
