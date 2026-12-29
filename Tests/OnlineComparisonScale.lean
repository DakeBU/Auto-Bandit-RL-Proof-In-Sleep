import BanditRLProof.OnlineComparisonScale
import Tests.OnlineComparisonLog
import Mathlib.Tactic

open Filter
open scoped Topology
noncomputable section
namespace Tests.OnlineComparisonScaleCanary

open BanditRL.OnlineLower Tests.OnlineComparisonLogCanary

theorem fee_zero (n : ℕ) : comparisonScale n 2 3 0 = 0 := by
  simp [comparisonScale]

theorem no_positive_budget_needed (n : ℕ) (hn : 1 < n) :
    comparisonScale n 1 1 (-1) / Real.sqrt (n*Real.log n) =
      Real.sqrt ((2*Real.log (Real.sqrt n/(-5))/Real.log n)/2) := by
  simpa using comparison_quotient n hn 1 1 (-1) (by norm_num) (by norm_num)

theorem constant_scale :
    Tendsto (fun n : ℕ => comparisonScale n 1 1 1 / Real.sqrt (n*Real.log n))
      atTop (𝓝 (Real.sqrt (1/2))) := by
  simpa using comparison_limit 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

theorem signed_limit :
    Tendsto (fun n : ℕ => -Real.sqrt (n*Real.log n)/comparisonScale n 1 1 1)
      atTop (𝓝 (-Real.sqrt 2)) := by
  have h : Tendsto (fun n : ℕ => -Real.sqrt (n*Real.log n) /
      (1*1*Real.sqrt (n*Real.log n))) atTop (𝓝 (-1)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (1:ℕ)] with n hn
    have hn' : (1:ℝ) < n := by exact_mod_cast hn
    have hp := zero_lt_one.trans hn'
    have hl := Real.log_pos hn'
    simp only [one_mul,neg_div,div_self (by positivity : Real.sqrt (n*Real.log n) ≠ 0)]
  simpa using rescale_comparison 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩) (fun n => -Real.sqrt (n*Real.log n)) (-1) h

end Tests.OnlineComparisonScaleCanary
