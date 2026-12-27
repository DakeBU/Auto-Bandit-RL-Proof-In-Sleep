import BanditRLProof.OnlineSmallRegret
import Tests.OnlineSmallRoot
import Tests.OnlineSmallImplicit
import Tests.OnlinePlayedEnergy
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineSmallRegretCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSmallRootCanary Tests.OnlineSmallImplicitCanary Tests.OnlinePlayedEnergyCanary

open Tests.OnlineSelfBoundedCanary

theorem comparator_one (T : ℕ) :
    regret interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast 1 T ≤ 8 + 2*Real.sqrt (2*T) := by
  have h := adaptive_small_loss interval 1 zero_le_one 2 (by norm_num) losses 1 twiceLast one_in T
    (fun _ _ => sq_global) (fun _ _ => sq_lower) (fun t _ => admissible t) (legal T) size_ok 1 one_in
  norm_num [losses,sqCost] at h ⊢
  exact h

theorem uniform_total (T : ℕ) :
    (∑ t ∈ range T, (losses t (output interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast t)).toReal) ≤ 8 := by
  have h := adaptive_zero_loss interval 1 zero_le_one 2 (by norm_num) losses 1 twiceLast one_in T
    (fun _ _ => sq_global) (fun _ _ => sq_lower) (fun t _ => admissible t) (legal T) size_ok 0 zero_in
    (fun t _ => by simp [losses,sqCost])
  norm_num at h
  exact h

theorem empty_horizon :
    regret interval (Real.sqrt 2 / 2) 1 losses 1 twiceLast 0 0 = 0 := by simp [regret]

theorem stay_zero (t : ℕ) :
    output interval (Real.sqrt 2 / 2) 1 losses 0 twiceLast t = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : selected interval (Real.sqrt 2 / 2) 1 losses 0 twiceLast t = 0 := by
      change 2 * output interval (Real.sqrt 2 / 2) 1 losses 0 twiceLast t = 0
      rw [ih,mul_zero]
    rw [output_succ,if_pos h,ih]

end Tests.OnlineSmallRegretCanary
