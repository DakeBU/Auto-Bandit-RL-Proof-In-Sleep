import BanditRLProof.OnlineRateLimit
import Tests.OnlinePenaltyLimit
import Tests.OnlineBudgetLimit
import Mathlib.Tactic

open Filter BanditRL.OnlineConvex
open scoped NNReal Topology
noncomputable section
namespace Tests.OnlineRateLimitCanary

open BanditRL.OnlineLower Tests.OnlinePenaltyLimitCanary Tests.OnlineBudgetLimitCanary

theorem horizon_two (ε : ℝ) :
    unconstrainedRate 2 1 1 ε/(1*1*Real.sqrt (2*Real.log 2)) =
      Real.sqrt (2*(lambertW (Real.sqrt 2*1*1/(5*ε)).toNNReal : ℝ)/Real.log 2) -
      1/Real.sqrt (Real.log 2) + (ε-2*1*1)/(1*1*Real.sqrt (2*Real.log 2)) := by
  simpa only [Nat.cast_ofNat] using rate_decomposition 2 (by decide) 1 1
    (by norm_num) (by norm_num) ε

theorem equal_bounds :
    Tendsto (fun n : ℕ => unconstrainedRate n 2 1 4/(2*1*Real.sqrt (n*Real.log n))) atTop (𝓝 1) :=
  theorem_5_8_limit 2 1 (by norm_num) (by norm_num) (fun _ => 4)
    4 4 (by norm_num) le_rfl (fun _ => ⟨le_rfl,le_rfl⟩)

theorem alternating_rate :
    Tendsto (fun n : ℕ => unconstrainedRate n 2 3 (if Even n then 1 else 3)/
      (2*3*Real.sqrt (n*Real.log n))) atTop (𝓝 1) :=
  theorem_5_8_limit 2 3 (by norm_num) (by norm_num) (fun n => if Even n then 1 else 3)
    1 3 (by norm_num) (by norm_num) oscillating_box

theorem both_parities :
    (if Even 10 then 1 else 3) ≠ (if Even 11 then 1 else 3) := by decide

end Tests.OnlineRateLimitCanary
