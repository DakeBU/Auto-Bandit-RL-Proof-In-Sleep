import BanditRLProof.OnlineRescaledBounds
import Tests.OnlineComparisonLog
import Tests.OnlineComparisonScale
import Mathlib.Tactic

open Filter
open scoped Topology
noncomputable section
namespace Tests.OnlineRescaledBoundsCanary

open BanditRL.OnlineLower Tests.OnlineComparisonLogCanary Tests.OnlineComparisonScaleCanary

theorem lower_unit :
    Tendsto (fun n : ℕ => unconstrainedRate n 1 1 1 / comparisonScale n 1 1 1) atTop
      (𝓝 (Real.sqrt 2)) :=
  lower_rescaled 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

theorem upper_unit :
    Tendsto (fun n : ℕ => tunedRate n 1 1 1 / comparisonScale n 1 1 1) atTop
      (𝓝 (Real.sqrt 2)) :=
  upper_rescaled 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

theorem ratio_alternates :
    Tendsto (fun n : ℕ => unconstrainedRate n 2 1 (if Even n then 1 else 4) /
      tunedRate n 2 1 (if Even n then 1 else 4)) atTop (𝓝 1) :=
  bound_ratio 2 1 (by norm_num) (by norm_num) (fun n => if Even n then 1 else 4)
    1 4 (by norm_num) (by intro n; dsimp only; split <;> norm_num)

theorem ratio_unit :
    Tendsto (fun n : ℕ => unconstrainedRate n 1 1 1 / tunedRate n 1 1 1) atTop (𝓝 1) :=
  bound_ratio 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

end Tests.OnlineRescaledBoundsCanary
