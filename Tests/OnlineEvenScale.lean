import BanditRLProof.OnlineEvenScale
import Tests.OnlineShorterGame
import Mathlib.Tactic

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineEvenScaleCanary

open BanditRL.OnlineLower Tests.OnlineShorterGameCanary

theorem relative_loss :
    Tendsto (fun n : ℕ => 1 - (↑(2*(n/2) : ℕ) : ℝ) / n) atTop (𝓝 0) := by
  simpa only [sub_self] using (tendsto_const_nhds (x := (1:ℝ))).sub even_length_ratio

theorem logarithm_of_last_even :
    Tendsto (fun n : ℕ => Real.log (2*(n/2) : ℕ) / Real.log n) atTop (𝓝 1) :=
  prefix_log_ratio _ even_length_ratio

theorem longer_index :
    Tendsto (fun n : ℕ => ((n+1:ℕ) : ℝ) / n) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => (1:ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have v := h.const_add 1
  rw [add_zero] at v
  apply v.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [Nat.cast_add, Nat.cast_one, add_div, div_self hp.ne']

theorem longer_root_scale :
    Tendsto (fun n : ℕ => Real.sqrt (((n+1:ℕ) : ℝ)*Real.log (n+1:ℕ)) /
      Real.sqrt ((n : ℝ)*Real.log n)) atTop (𝓝 1) :=
  prefix_scale_ratio _ longer_index

end Tests.OnlineEvenScaleCanary
