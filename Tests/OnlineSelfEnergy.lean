import BanditRLProof.OnlineSelfEnergy
import Tests.OnlineSelfBounded
import Tests.OnlineSelfRestriction
import Tests.OnlineSelfFloor
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineSelfEnergyCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSelfBoundedCanary Tests.OnlineSelfRestrictionCanary Tests.OnlineSelfFloorCanary

theorem sq_euclidean (x g : ℝ) (hg : g ∈ SourceSubdifferential sqCost x) :
    ‖g‖^2 ≤ 2*2*((sqCost x).toReal - (⨅ y, sqCost y).toReal) :=
  ((self_euclidean _ _ _).mp sq_self).2.2.2 x (mem_univ _) g hg

theorem gained_cap (g : ℝ) (hg : g ∈ SourceSubdifferential sqCost 1) : ‖g‖^2 ≤ 4 := by
  have h := self_energy _ _ _ restricted_exact (by norm_num) sq_lower 1
    (Set.mem_singleton 1) g hg
  norm_num [sqCost] at h ⊢
  exact h

theorem sharp_cap : ∃ g ∈ SourceSubdifferential sqCost 1, ‖g‖^2 = 4 :=
  ⟨2,nonzero_support,by norm_num⟩

theorem smaller_invalid : ¬ SelfBoundedOn (fun z => ‖z‖) sqCost {1} 1 := by
  intro h
  have h' := self_energy _ _ _ h zero_le_one sq_lower 1 (Set.mem_singleton 1) 2 nonzero_support
  norm_num [sqCost] at h'

end Tests.OnlineSelfEnergyCanary
