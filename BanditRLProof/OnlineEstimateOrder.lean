import BanditRLProof.OnlineRootSchedule

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 4.10, pp. 13–14, 19–20 and 37–38.
Remark 4.10. The logarithmic estimate is eventually smaller for fixed positive parameters. At one and two rounds the constants can give different orders.
-/

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem large_prefix (μ L D : ℝ) (hm : 0 < μ) (hL : 0 < L) (hd : 0 < D) :
    ∀ᶠ T : ℕ in atTop, logEstimate μ L T < rootEstimate D L T := by
  have ht : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : Tendsto (fun T : ℕ => (1 + Real.log (T : ℝ)) / Real.sqrt (T : ℝ)) atTop (nhds 0) := by
    have hv := (isLittleO_log_rpow_rpow_atTop 1
      (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht
    have hw := (Real.tendsto_sqrt_atTop.comp ht).const_div_atTop (1:ℝ)
    simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_one, add_div, add_zero]
      using hw.add hv
  have hK : 0 < L^2 / (2*μ) := div_pos (sq_pos_of_pos hL) (mul_pos (by norm_num) hm)
  have hc := hz.eventually (gt_mem_nhds (div_pos (by positivity : 0 < D^2*L/2) hK))
  filter_upwards [hc,eventually_gt_atTop 0] with T h hp
  have hr : logEstimate μ L T / Real.sqrt (T:ℝ) < D^2*L/2 := by
    rw [logEstimate,mul_div_assoc,mul_comm]
    exact (lt_div_iff₀ hK).mp h
  have hs : 0 < Real.sqrt (T:ℝ) := by positivity
  have ht' : ((T-1:ℕ):ℝ)+1 = (T:ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp.ne')
  apply lt_of_lt_of_le ((div_lt_iff₀ hs).mp hr)
  unfold rootEstimate
  have he : D^2*L/2 * Real.sqrt (T:ℝ) = D^2 / (2 * rootSchedule L (T-1)) := by
    rw [rootSchedule,ht']
    field_simp
  rw [he]
  apply le_add_of_nonneg_right
  exact sum_nonneg fun t _ => mul_nonneg (half_pos (root_positive L hL t)).le (sq_nonneg _)

theorem early_reversal :
    rootEstimate 1 8 1 < logEstimate 2 8 1 := by
  norm_num [rootEstimate,logEstimate,rootSchedule]

theorem pair_order :
    logEstimate 2 3 2 < rootEstimate 1 3 2 := by
  have hl : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs : 4/3 < Real.sqrt 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hr : rootEstimate 1 3 2 = 3/2 + 9/4 * Real.sqrt 2 := by
    norm_num [rootEstimate,rootSchedule,Finset.sum_range_succ]
    field_simp
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [hr,logEstimate]
  norm_num
  linarith

end BanditRL.OnlineSubgradientPolicy
