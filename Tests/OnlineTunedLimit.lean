import BanditRLProof.OnlineTunedLimit
import Tests.OnlineHorizonTilt
import Tests.OnlineTunedRate
import Mathlib.Tactic

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineTunedLimitCanary

open BanditRL.OnlineLower Tests.OnlineHorizonTiltCanary Tests.OnlineTunedRateCanary

theorem ratio_without_budget (n : ℕ) (hn : 1 < n) :
    tunedRate n 1 1 0 / Real.sqrt (n*Real.log n) =
      1 - Real.log (Real.log n)/Real.log n/2 + (-1)/Real.log n := by
  simpa using tuned_ratio n hn 1 1 0 (by norm_num) (by norm_num)

theorem constant_refund :
    Tendsto (fun n : ℕ => 1/Real.sqrt (n*Real.log n)) atTop (𝓝 0) := by
  simpa using horizon_refund 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n;exact ⟨le_rfl,le_rfl⟩)

theorem fee_alternates :
    Tendsto (fun n : ℕ => (Real.log (12/(if Even n then 3 else 1)) - 1)/Real.log n)
      atTop (𝓝 0) := by
  have h := horizon_log_fee 2 3 (by norm_num) (by norm_num) (fun n => if Even n then 3 else 1)
    1 3 (by norm_num) (by intro n; dsimp only; split <;> norm_num)
  norm_num at h
  exact h

theorem odd_prices :
    Tendsto (fun n : ℕ => tunedRate n 2 1 (if Even n then 1 else 4)/
      (2*Real.sqrt (n*Real.log n))) atTop (𝓝 1) := by
  simpa using tuned_limit 2 1 (by norm_num) (by norm_num) (fun n => if Even n then 1 else 4)
    1 4 (by norm_num) (by intro n; dsimp only; split <;> norm_num)

theorem constant_price :
    Tendsto (fun n : ℕ => tunedRate n 1 1 1 / Real.sqrt (n*Real.log n)) atTop (𝓝 1) := by
  simpa using tuned_limit 1 1 (by norm_num) (by norm_num) (fun _ => 1) 1 1
    (by norm_num) (by intro n; exact ⟨le_rfl,le_rfl⟩)

end Tests.OnlineTunedLimitCanary
