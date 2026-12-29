import BanditRLProof.OnlineKinkSelfBound
import Tests.OnlineKinkTranslation
import Tests.OnlineKinkEnergy
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineKinkSelfBoundCanary

open BanditRL.OnlineSmallLoss Tests.OnlineKinkTranslationCanary Tests.OnlineKinkEnergyCanary

theorem no_gradient (g : ℝ) : ¬ HasGradientAt shiftedKink g 2 := by
  intro h
  exact shifted_nondifferentiable h.hasFDerivAt.differentiableAt

theorem cannot_use_eight :
    ¬ SelfBoundedOn (fun x : ℝ => ‖x‖) (fun z => (shiftedKink z : EReal)) univ 8 := by
  intro h
  exact (by norm_num : ¬ (9:ℝ) ≤ 8) (shifted_sharp 8 h)

theorem cannot_use_negative :
    ¬ SelfBoundedOn (fun x : ℝ => ‖x‖) (fun z => (shiftedKink z : EReal)) univ (-1) := by
  intro h
  linarith [shifted_sharp (-1) h]

theorem larger_bound :
    SelfBoundedOn (fun x : ℝ => ‖x‖) (fun z => (shiftedKink z : EReal)) univ 10 := by
  apply self_mono _ _ univ 9 example_4_28
  · exact Subset.rfl
  · norm_num

theorem threshold (s : ℝ) :
    SelfBoundedOn (fun x : ℝ => ‖x‖) (fun z => (shiftedKink z : EReal)) univ s ↔ 9 ≤ s := by
  refine ⟨shifted_sharp s, fun h => ?_⟩
  exact self_mono _ _ univ 9 example_4_28 univ Subset.rfl s h

end Tests.OnlineKinkSelfBoundCanary
