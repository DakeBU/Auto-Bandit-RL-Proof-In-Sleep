import BanditRLProof.OnlineComparisonLog
import Mathlib.Tactic

open Filter
open scoped Topology
noncomputable section
namespace Tests.OnlineComparisonLogCanary

open BanditRL.OnlineLower

theorem edge_zero : comparisonScale 25 1 1 1 = 0 := by
  norm_num [comparisonScale,show Real.sqrt 25 = 5 by norm_num]

theorem after_edge : 0 < comparisonScale 100 1 1 1 := by
  have hh : Real.sqrt 100 = 10 := by norm_num
  have hx : 1 < Real.sqrt 100*1*1/(5*1) := by rw [hh]; norm_num
  have hl := Real.log_pos hx
  unfold comparisonScale
  positivity

theorem fee_at_edge :
    0 = 1 + 2*((Real.log 2-1)/Real.log 25) + 2*(1-Real.log 10)/Real.log 25 := by
  have hx := comparison_log 25 (by decide) 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  norm_num [show Real.sqrt 25 = 5 by norm_num] at hx
  exact hx

theorem log_alternates :
    Tendsto (fun n : ℕ => 2*Real.log (Real.sqrt n*2*1/(5*(if Even n then 1 else 4)))/Real.log n)
      atTop (𝓝 1) :=
  comparison_log_limit 2 1 (by norm_num) (by norm_num) (fun n => if Even n then 1 else 4)
    1 4 (by norm_num) (by intro n; dsimp only; split <;> norm_num)

theorem eventually_strict :
    ∀ᶠ n : ℕ in atTop, 0 < comparisonScale n 1 1 1 := by
  filter_upwards [comparison_positive 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)] with n h
  exact h.2

end Tests.OnlineComparisonLogCanary
