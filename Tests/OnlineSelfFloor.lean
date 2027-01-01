import BanditRLProof.OnlineSelfFloor
import Tests.OnlineSelfBounded
import Tests.OnlineSelfRestriction
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineSelfFloorCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSelfBoundedCanary Tests.OnlineSelfRestrictionCanary

theorem sq_at_zero : SourceSubdifferential sqCost 0 = {0} :=
  self_minimum _ _ _ _ sq_self 0 (mem_univ _) (fun y => by simpa [sqCost] using sq_lower y)

theorem nonzero_support : (2 : ℝ) ∈ SourceSubdifferential sqCost 1 := by
  simpa using sq_support 1

theorem restricted_minimum_insufficient : SourceSubdifferential sqCost 1 ≠ {0} := by
  intro h
  have t := nonzero_support
  rw [h] at t
  norm_num at t

theorem coarse_floor : ‖(2 : ℝ)‖^2 ≤ 8 := by
  have h := self_lower _ _ _ _ restricted_exact (by norm_num) (-1)
    (fun y => (show ((-1:ℝ) : EReal) ≤ 0 by norm_num).trans (sq_lower y)) 1
    (Set.mem_singleton 1) 2 nonzero_support
  rw [euclidean_dual] at h
  norm_num [sqCost] at h ⊢

end Tests.OnlineSelfFloorCanary
