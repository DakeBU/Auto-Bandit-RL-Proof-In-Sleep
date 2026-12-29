import BanditRLProof.OnlineKinkEnergy
import Tests.OnlineKinkTranslation
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineKinkEnergyCanary

open BanditRL.OnlineSmallLoss Tests.OnlineKinkTranslationCanary

theorem floor_attained : (⨅ x : ℝ, (shiftedKink x : EReal)) = (shiftedKink 1 : EReal) := by
  rw [shifted_floor]
  norm_num [shiftedKink]

theorem zero_gap : shiftedKink 1 - 3/2 = 0 := by
  norm_num [shiftedKink]

theorem endpoint_tight :
    (3:ℝ) ∈ SourceSubdifferential (fun z => (shiftedKink z : EReal)) 2 ∧
      (3:ℝ)^2 = 18 * (shiftedKink 2 - 3/2) := by
  rw [whole_interval]
  norm_num [shiftedKink]

theorem right_slack : (4:ℝ)^2 < 18 * (shiftedKink 3 - 3/2) := by
  norm_num [shiftedKink]

theorem left_bound :
    ∀ g ∈ SourceSubdifferential (fun z => (shiftedKink z : EReal)) 0,
      g^2 ≤ 18 * (shiftedKink 0 - 3/2) :=
  shifted_energy 0

end Tests.OnlineKinkEnergyCanary
