import BanditRLProof.OnlineSelfRestriction
import Tests.OnlineSelfBounded
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineSelfRestrictionCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSelfBoundedCanary

theorem restricted :
    SelfBoundedOn (fun z => ‖z‖) sqCost (Set.Icc 1 2) 3 :=
  self_mono _ _ _ _ sq_self _ (subset_univ _) _ (by norm_num)

theorem restricted_exact :
    SelfBoundedOn (fun z => ‖z‖) sqCost {1} 2 :=
  self_mono _ _ _ _ sq_self _ (subset_univ _) _ le_rfl

theorem restricted_positive_gap : (⨅ y, sqCost y).toReal < (sqCost 1).toReal := by
  rw [sq_floor]
  simp [sqCost]

theorem convex_restriction : ConvexOn ℝ (Set.Icc 1 2) (fun x => (sqCost x).toReal) :=
  (self_chord _ _ _ _ restricted (convex_Icc 1 2)).2

theorem finite_interval : Set.Icc 1 2 ⊆ effectiveDomain sqCost :=
  (self_chord _ _ _ _ restricted (convex_Icc 1 2)).1

end Tests.OnlineSelfRestrictionCanary
