import BanditRLProof.OnlineBudgetLimit
import Tests.OnlinePenaltyLimit
import Mathlib.Tactic

open Filter BanditRL.OnlineConvex
open scoped NNReal Topology
noncomputable section
namespace Tests.OnlineBudgetLimitCanary

open BanditRL.OnlineLower Tests.OnlinePenaltyLimitCanary

theorem oscillating_box (n : ℕ) :
    (1:ℝ) ≤ (if Even n then 1 else 3) ∧ (if Even n then (1:ℝ) else 3) ≤ 3 := by
  split <;> norm_num

theorem oscillating_lambert :
    Tendsto (fun n : ℕ => 2*(lambertW (Real.sqrt n*2*3/(5*(if Even n then 1 else 3))).toNNReal : ℝ)/
      Real.log n) atTop (𝓝 1) :=
  bounded_balance_limit 2 3 (by norm_num) (by norm_num) (fun n => if Even n then 1 else 3)
    1 3 (by norm_num) (by norm_num) oscillating_box

theorem unit_scale :
    Tendsto (fun n : ℕ => Real.sqrt (n*Real.log n)) atTop atTop := by
  simpa only [one_mul] using rate_scale_top 1 1 (by norm_num) (by norm_num)

theorem variable_tail :
    Tendsto (fun n : ℕ => ((if Even n then 1 else 3)-2*2*3)/(2*3*Real.sqrt (n*Real.log n)))
      atTop (𝓝 0) :=
  bounded_remainder 2 3 (by norm_num) (by norm_num) (fun n => if Even n then 1 else 3)
    1 3 (by norm_num) (by norm_num) oscillating_box

end Tests.OnlineBudgetLimitCanary
