import BanditRLProof.OnlinePenaltyLimit
import Mathlib.Tactic

open Filter BanditRL.OnlineConvex
open scoped NNReal Topology
noncomputable section
namespace Tests.OnlinePenaltyLimitCanary

open BanditRL.OnlineLower

theorem root_scale_one :
    Tendsto (fun n : ℕ => (Real.sqrt n).toNNReal) atTop atTop := by
  simpa only [mul_one] using root_scale_top 1 (by norm_num)

theorem log_constant_two :
    Tendsto (fun n : ℕ => 2*Real.log (Real.sqrt n*2)/Real.log n) atTop (𝓝 1) :=
  log_root_scale 2 (by norm_num)

theorem one_is_excluded (C : ℝ) : normalizedPenalty 1 C = 0 := by
  simp [normalizedPenalty]

theorem constant_five :
    Tendsto (fun n : ℕ => normalizedPenalty n 5) atTop (𝓝 1) :=
  penalty_limit 5 (by norm_num)

theorem negative_order :
    normalizedPenalty 2 (-1) ≤ normalizedPenalty 2 0 :=
  penalty_order 2 (by decide) _ _ (by norm_num)

end Tests.OnlinePenaltyLimitCanary
