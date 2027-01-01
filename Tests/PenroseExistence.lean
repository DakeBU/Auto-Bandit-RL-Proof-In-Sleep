import BanditRLProof.RL.PenroseExistence
import Tests.PenrosePair
import Tests.PenroseMinimum
import Mathlib.Tactic

open Set
open scoped InnerProductSpace
noncomputable section
namespace Tests.PenroseExistenceCanary

open BanditRLProof.PolicyGradient Tests.PenrosePairCanary Tests.PenroseMinimumCanary

theorem fit_agrees (H : Plane →ₗ[ℝ] Plane) (h : PenrosePair (cell true false) H) :
    cell true false (H (point 7 3)) = point 0 3 := by
  rw [penrose_fit _ _ _ h lower_shift]
  ext i
  cases i <;> simp [cell, point]

theorem transpose_forced (H : Plane →ₗ[ℝ] Plane) (h : PenrosePair (cell true false) H) :
    H = cell false true := penrose_unique _ _ _ h lower_shift

theorem inverse_zero : PenrosePair (0 : ℝ →ₗ[ℝ] ℝ) 0 := by
  simp [PenrosePair]

theorem identity_pair :
    PenrosePair (LinearMap.id : Plane →ₗ[ℝ] Plane) LinearMap.id := by
  simp [PenrosePair]

theorem zero_unique (H : ℝ →ₗ[ℝ] ℝ) (h : PenrosePair 0 H) : H = 0 :=
  penrose_unique _ _ _ h inverse_zero

theorem zero_dimension (F : EuclideanSpace ℝ Empty →ₗ[ℝ] EuclideanSpace ℝ Empty) :
    ∃! G, PenrosePair F G := penrose_exists F

theorem all_singular (F : Plane →ₗ[ℝ] Plane) :
    ∃! G, PenrosePair F G := penrose_exists F

end Tests.PenroseExistenceCanary
