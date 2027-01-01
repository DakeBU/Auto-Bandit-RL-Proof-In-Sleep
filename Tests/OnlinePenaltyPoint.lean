import BanditRLProof.OnlinePenaltyPoint
import Tests.OnlineLambertOrder
import Mathlib.Tactic

open BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlinePenaltyPointCanary

open BanditRL.OnlineLower Tests.OnlineLambertOrderCanary

theorem level_zero : penaltyLevel 0 = 0 := by
  simp [penaltyLevel,inverse_at_origin]

theorem negative_level : penaltyLevel (-1) = 0 := by
  unfold penaltyLevel
  rw [Real.toNNReal_of_nonpos (by have := Real.sqrt_nonneg (Real.exp 1); linarith)]
  exact inverse_at_origin

theorem half_below :
    penaltyLevel (1/2) < 1/2 := by
  rw [lt_iff_not_ge,penalty_threshold _ (by norm_num)]
  norm_num

theorem level_one : penaltyLevel 1 = 1/2 := by
  apply le_antisymm _ ((penalty_threshold _ (by norm_num)).2 le_rfl)
  have p : 0 ≤ penaltyLevel 1 := (lambertW _).property
  apply (product_exp_order _ _ p (by norm_num)).mp
  rw [penalty_equation _ (by norm_num),root_e_eq]
  exact le_of_eq (by ring)

theorem first_boundary : Real.sqrt (2*penaltyLevel 1-1) = 0 := by
  norm_num [level_one]

theorem normalized_two :
    (1 + (Real.sqrt (2*penaltyLevel 2-1))^2) *
      Real.exp ((Real.sqrt (2*penaltyLevel 2-1))^2/2) = 2 :=
  penalty_stationary _ (by norm_num)

end Tests.OnlinePenaltyPointCanary
