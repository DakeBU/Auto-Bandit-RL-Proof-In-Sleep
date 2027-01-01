import BanditRLProof.OnlineSmoothSelf
import Tests.OnlinePlayedEnergy
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineSmoothSelfCanary

open BanditRL.OnlineSmallLoss

theorem floor_negative :
    (⨅ _ : ℝ, ((-3 : ℝ) : EReal)) = (sInf (Set.range (fun _ : ℝ => (-3 : ℝ))) : ℝ) := by
  apply lifted_infimum
  exact ⟨-3, by simp⟩

theorem no_lower_bound : ¬ BddBelow (Set.range (fun x : ℝ => x)) := by
  rintro ⟨b, hb⟩
  have h := hb (Set.mem_range_self (f := fun x : ℝ => x) (b-1))
  exact (not_le.mpr (sub_lt_self b zero_lt_one)) h

theorem nonattained_test :
    (⨅ x : ℝ, (Real.exp x : EReal)) = (sInf (Set.range Real.exp) : ℝ) := by
  refine lifted_infimum _ ⟨0, ?_⟩
  rintro _ ⟨x,rfl⟩
  exact (Real.exp_pos x).le

theorem flat_self :
    SelfBoundedOn (fun x : ℝ => ‖x‖) (fun _ => ((-1 : ℝ) : EReal)) univ 0 := by
  apply smooth_self _ (fun _ => -1)
  · exact ⟨norm_nonneg, fun _ => norm_eq_zero, fun a x => norm_smul a x, norm_add_le⟩
  · exact convexOn_const _ convex_univ
  · exact ⟨-1, by simp⟩
  · apply (BanditRLProof.PolicyGradient.smooth_equiv le_rfl).mp
    refine ⟨differentiable_const _, fun x y => ?_⟩
    simp

end Tests.OnlineSmoothSelfCanary
