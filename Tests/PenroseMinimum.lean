import BanditRLProof.RL.PenroseMinimum
import Tests.PenrosePair
import Mathlib.Tactic

open Set
open scoped InnerProductSpace
noncomputable section
namespace Tests.PenroseMinimumCanary

open BanditRLProof.PolicyGradient Tests.PenrosePairCanary

theorem exact_shift : cell true false (point 3 4) = point 0 3 := by
  ext i
  cases i <;> simp [cell, point]

theorem shift_splits :
    ‖point 3 4‖^2 = ‖cell false true (point 0 3)‖^2 +
      ‖point 3 4 - cell false true (point 0 3)‖^2 :=
  (penrose_solution _ _ lower_shift _ _ exact_shift).2

theorem strip_second : cell false true (point 0 3) = point 3 0 := by
  ext i
  cases i <;> simp [cell, point]

theorem strict_shortening : ‖point 3 0‖ < ‖point 3 4‖ := by
  have h := penrose_minimum _ _ lower_shift _ _ exact_shift
  rw [strip_second] at h
  refine lt_of_le_of_ne h.1 ?_
  intro he
  have q := congrArg (fun z : Plane => z true) (h.2.mp he)
  norm_num [point] at q

theorem singular_equal (x : Plane) (h : cell false false x = point 2 0) :
    ‖cell false false (point 2 0)‖ = ‖x‖ ↔ x = cell false false (point 2 0) :=
  (penrose_minimum _ _ project_first _ _ h).2

end Tests.PenroseMinimumCanary
