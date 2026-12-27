import BanditRLProof.OnlineFixedAbsorb
import Tests.OnlineFixedPlayed
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineSubgradientPolicy
noncomputable section
namespace Tests.OnlineFixedAbsorbCanary

open BanditRL.OnlineSmallLoss Tests.OnlineFixedPlayedCanary

open Tests.OnlineSelfBoundedCanary Tests.OnlinePlayedEnergyCanary

theorem absorb_edge : (3:ℝ) - 1 ≤ (1/2)/(1-1/2)*1 + (1/2)/(1-1/2) := by
  apply absorb_played <;> norm_num

theorem half_edge : (3:ℝ)-1 ≤ 2*(1/2)*1+2*(1/2) := by
  apply half_played <;> norm_num

theorem scale_zero : (3:ℝ)-2 ≤ 2*0*2+2*1 := by
  apply half_played <;> norm_num

theorem singular_divisor :
    1 - ((1:ℝ)/2)*2 = 0 ∧ regret interval (fun _ => 1/2) losses 1 twiceLast 0 1 > 0 := by
  rw [single_regret]
  norm_num

theorem oversized_step :
    ¬ regret interval (fun _ => 1) losses 1 twiceLast 0 1 ≤
      (1:ℝ)*2 / (1-1*2) * 0 + ‖(0:ℝ)-1‖^2 / (2*1*(1-1*2)) := by
  rw [single_regret]
  norm_num

theorem absorbed_quarter (T : ℕ) :
    regret interval (fun _ => 1/4) losses 1 twiceLast 0 T ≤ 4 := by
  have e := fixed_absorbed interval (1/4) (by norm_num) 2 (by norm_num) losses 1 twiceLast one_in T
    (fun _ _ => sq_lower) (fun t _ => admissible t) (fixed_legal _ T) 0 zero_in (by norm_num)
  norm_num [losses, sqCost] at e
  exact e

end Tests.OnlineFixedAbsorbCanary
