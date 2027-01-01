import BanditRLProof.OnlineUnconstrainedRate
import BanditRLProof.OnlineLambertLimit
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Combine the fixed-scale logarithmic limit with the asymptotic formula in Theorem A.4.
-/

open Filter BanditRL.OnlineConvex
open scoped NNReal Topology
noncomputable section
namespace BanditRL.OnlineLower

def normalizedPenalty (n : ℕ) (C : ℝ) : ℝ :=
  2*(lambertW (Real.sqrt n*C).toNNReal : ℝ)/Real.log n

theorem root_scale_top (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => (Real.sqrt n*C).toNNReal) atTop atTop := by
  apply NNReal.tendsto_coe_atTop.mp
  have ht : Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  apply (ht.atTop_mul_const hC).congr'
  filter_upwards with n
  exact (Real.coe_toNNReal _ (by positivity)).symm

theorem log_root_scale (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => 2*Real.log (Real.sqrt n*C)/Real.log n) atTop (𝓝 1) := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hs := tendsto_const_nhds (f := atTop (α := ℕ)) (x := 2*Real.log C)
  have hp := (hs.div_atTop ht).const_add (1:ℝ)
  rw [add_zero] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
  have pn : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos pn
  rw [Real.log_mul (by positivity) hC.ne',Real.log_sqrt (by positivity)]
  field_simp

theorem penalty_limit (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ => normalizedPenalty n C) atTop (𝓝 1) := by
  have h := (lambert_limit.comp (root_scale_top C hC)).mul (log_root_scale C hC)
  rw [one_mul] at h
  apply h.congr'
  have hs : Tendsto (fun n : ℕ => Real.sqrt n*C) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const hC
  filter_upwards [hs.eventually (eventually_gt_atTop 1)] with n hn
  have hl := Real.log_pos hn
  dsimp [Function.comp_def,normalizedPenalty]
  rw [max_eq_left (by positivity : 0 ≤ Real.sqrt n*C)]
  field_simp

theorem penalty_order (n : ℕ) (hn : 1 < n) (a b : ℝ) (h : a ≤ b) :
    normalizedPenalty n a ≤ normalizedPenalty n b := by
  have pn : (1:ℝ) < n := by exact_mod_cast hn
  apply div_le_div_of_nonneg_right _ (Real.log_pos pn).le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact nonnegative_lambert_order _ _ (Real.toNNReal_mono (mul_le_mul_of_nonneg_left h (by positivity)))

end BanditRL.OnlineLower
