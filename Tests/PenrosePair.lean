import BanditRLProof.RL.PenrosePair
import Mathlib.Tactic

open Set
open scoped InnerProductSpace
noncomputable section
namespace Tests.PenrosePairCanary

open BanditRLProof.PolicyGradient

abbrev Plane := EuclideanSpace ℝ Bool

def point (x y : ℝ) : Plane := WithLp.toLp 2 (fun i => if i then y else x)

def cell (i j : Bool) : Plane →ₗ[ℝ] Plane where
  toFun x := WithLp.toLp 2 (fun k => if k = i then x j else 0)
  map_add' x y := by
    ext k
    by_cases hk : k = i <;> simp [hk]
  map_smul' a x := by
    ext k
    by_cases hk : k = i <;> simp [hk]

theorem plane_inner (x y : Plane) :
    inner ℝ x y = y true * x true + y false * x false := by
  exact (EuclideanSpace.inner_eq_star_dotProduct x y).trans (by simp [dotProduct])

theorem project_first : PenrosePair (cell false false) (cell false false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    ext k
    cases k <;> simp [cell]
  · intro x
    ext k
    cases k <;> simp [cell]
  · intro x y
    rw [plane_inner, plane_inner]
    simp [cell]
  · intro x y
    rw [plane_inner, plane_inner]
    simp [cell]

theorem lower_shift : PenrosePair (cell true false) (cell false true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    ext k
    cases k <;> simp [cell]
  · intro x
    ext k
    cases k <;> simp [cell]
  · intro x y
    rw [plane_inner, plane_inner]
    simp [cell]
  · intro x y
    rw [plane_inner, plane_inner]
    simp [cell]

theorem information_lost : cell true false (point 0 9) = 0 := by
  ext i
  cases i <;> simp [cell, point]

theorem datum_missed :
    cell true false (cell false true (point 7 3)) ≠ point 7 3 := by
  intro h
  have q := congrArg (fun z : Plane => z false) h
  norm_num [cell, point] at q

theorem residual_missed (z : Plane) :
    inner ℝ (point 7 3 - cell true false (cell false true (point 7 3))) (cell true false z) = 0 :=
  penrose_residual _ _ lower_shift _ _

theorem solution_orthogonal (y : Plane) :
    inner ℝ (cell false true y) (point 0 9) = 0 :=
  penrose_kernel _ _ lower_shift _ _ information_lost

end Tests.PenrosePairCanary
