import BanditRLProof.RL.LinearBatchCost

open BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.LinearBatchCostCanary

theorem unit_accuracy (H d : ℕ) (hh : 0 < H) (hd : 0 < d) :
    let ε := targetTolerance H d 1 1 1
    let u := 78732 * (d:ℝ)^2 * (H:ℝ)^5 * rankLog H d 1 1 (targetScale H d 1)
    (linearBatch H d 0 ε (1/2) : ℝ) ≤ u * (2 + Real.log u + Real.log 4) := by
  intro ε u
  have h := linear_batch_cost H d 0 (1/2) 1 hh hd le_rfl (by norm_num)
    (by norm_num) zero_lt_one le_rfl
  norm_num [ε,u] at h ⊢
  exact h

theorem slack_for_rounding (H d : ℕ) (W p α : ℝ)
    (hh : 0 < H) (hd : 0 < d) (hw : 0 ≤ W) (hp : 0 < p) (hp' : p < 1)
    (ha : 0 < α) (ha' : α ≤ 1) :
    let C := max 1 (2*W)
    let L := rankLog H d 1 C (targetScale H d α)
    let u := 78732 * (d:ℝ)^2 * (H:ℝ)^5 * L / α^2
    4 / targetTolerance H d 1 C α ≤ u * (2 + Real.log ((1+4*W)*u) + Real.log (2/p)) := by
  intro C L u
  refine le_trans ?_ (linear_batch_cost H d W p α hh hd hw hp hp' ha ha')
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_left _ _))

end Tests.LinearBatchCostCanary
