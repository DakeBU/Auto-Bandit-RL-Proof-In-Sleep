import BanditRLProof.OnlineFixedPlayed
import Tests.OnlinePlayedEnergy
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace Tests.OnlineFixedPlayedCanary

open BanditRL.OnlineSmallLoss

open Tests.OnlineSelfBoundedCanary Tests.OnlinePlayedEnergyCanary

theorem fixed_legal (η : ℝ) (T : ℕ) :
    LegalFeedback interval (fun _ => η) losses 1 twiceLast T := fun _ _ => sq_support _

theorem selected_initial (η : ℝ) :
    selected interval (fun _ => η) losses 1 twiceLast 0 = 2 := by
  change (2:ℝ)*1 = 2
  norm_num

theorem single_regret (η : ℝ) :
    regret interval (fun _ => η) losses 1 twiceLast 0 1 = 1 := by
  rw [regret, Finset.sum_range_one]
  change (sqCost 1).toReal - (sqCost 0).toReal = 1
  norm_num [sqCost]

theorem fixed_energy_control (η : ℝ) (T : ℕ) :
    (∑ t ∈ range T, ‖selected interval (fun _ => η) losses 1 twiceLast t‖^2) ≤
      4 * ∑ t ∈ range T, (sqCost (output interval (fun _ => η) losses 1 twiceLast t)).toReal := by
  simpa [losses, show (2:ℝ)*2=4 by norm_num] using fixed_play_energy interval η 2 (by norm_num) losses 1 twiceLast
    one_in T (fun _ _ => sq_lower) (fun t _ => admissible t) (fixed_legal η T)

theorem implicit_empty (η : ℝ) (h : 0 < η) :
    regret interval (fun _ => η) losses 1 twiceLast 0 0 ≤ 1/(2*η) := by
  have e := fixed_implicit interval η h 2 (by norm_num) losses 1 twiceLast one_in 0
    (fun _ _ => sq_lower) (fun t _ => admissible t) (fixed_legal η 0) 0 zero_in
  simpa using e

end Tests.OnlineFixedPlayedCanary
