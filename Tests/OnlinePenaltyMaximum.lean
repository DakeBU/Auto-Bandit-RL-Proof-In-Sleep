import BanditRLProof.OnlinePenaltyMaximum
import Tests.OnlineLambertOrder
import Tests.OnlinePenaltyPoint
import Mathlib.Tactic

open BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlinePenaltyMaximumCanary

open BanditRL.OnlineLower Tests.OnlineLambertOrderCanary Tests.OnlinePenaltyPointCanary

theorem one_tangent (x : ℝ) (hx : 0 ≤ x) :
    x^2*x/2 ≤ penaltyObjective 1 0 - penaltyObjective 1 x := by
  simpa using penalty_gap 1 0 x hx (by norm_num)

theorem signed_tangent :
    Real.exp ((-1:ℝ)^2/2) * (((0:ℝ)-(-1))^2*(0+2*(-1))/2) ≤
      penaltyObjective (2*Real.exp (1/2)) (-1) - penaltyObjective (2*Real.exp (1/2)) 0 :=
  penalty_gap _ _ _ le_rfl (by norm_num)

theorem max_boundary (x : ℝ) (hx : 0 ≤ x) :
    penaltyObjective 1 x ≤ 0 := by
  have h := penalty_argmax 1 le_rfl x hx
  rw [first_boundary] at h
  simpa [penaltyObjective] using h

theorem unique_boundary (x : ℝ) (hx : 0 ≤ x) :
    penaltyObjective 1 x = 0 ↔ x = 0 := by
  have h := penalty_unique 1 le_rfl x hx
  rw [first_boundary] at h
  simpa [penaltyObjective] using h

theorem strict_boundary : penaltyObjective 1 1 < 0 :=
  lt_of_le_of_ne (max_boundary 1 (by norm_num)) (fun h => one_ne_zero ((unique_boundary 1 (by norm_num)).mp h))

theorem attained_value :
    penaltyObjective 3 (Real.sqrt (2*penaltyLevel 3-1)) =
      3 * Real.sqrt (2*penaltyLevel 3-1) * (1 - 1/(2*penaltyLevel 3)) :=
  penalty_max_value _ (by norm_num)

end Tests.OnlinePenaltyMaximumCanary
