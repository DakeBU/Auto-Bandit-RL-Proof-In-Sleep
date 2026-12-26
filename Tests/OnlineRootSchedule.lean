import BanditRLProof.OnlineRootSchedule
import Mathlib.Tactic

open Filter Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineRootScheduleCanary

open BanditRL.OnlineSubgradientPolicy

theorem root_first : rootSchedule 3 0 = 1/3 := by norm_num [rootSchedule]

theorem root_fourth : rootSchedule 3 3 = 1/6 := by
  have h : Real.sqrt ((3:ℕ)+1) = 2 := by
    norm_num only [Nat.cast_ofNat]
  rw [rootSchedule,h]
  norm_num

theorem root_drop : rootSchedule 3 8 ≤ rootSchedule 3 1 :=
  root_antitone _ (by norm_num) (by decide)

theorem zero_parameter : rootSchedule 0 5 = 0 := by norm_num [rootSchedule]

theorem every_rate_pos (t : ℕ) : 0 < rootSchedule 3 t :=
  root_positive _ (by norm_num) t

theorem direct_root (T : ℕ) (h : 0 < T) :
    regret unitInterval (rootSchedule 3) (squareStream (fun _ => 0)) 0 observedSlope 0 T ≤
      rootEstimate 1 3 T := by
  apply root_regret unitInterval 1 3 (by norm_num) _ 0 observedSlope T h
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) _
    (fun i _ => square_available _ i) (square_feedback _ _ _ _) _ 0
    (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
  · intro x hx y hy
    change x ∈ Icc (0:ℝ) 1 at hx
    change y ∈ Icc (0:ℝ) 1 at hy
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  · intro i hi
    rw [observed_square]
    have hm := output_mem unitInterval (rootSchedule 3) (squareStream (fun _ => 0)) 0 observedSlope
      (show (0:ℝ) ∈ Icc (0:ℝ) 1 by norm_num) i
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hm.1,hm.2]

end Tests.OnlineRootScheduleCanary
