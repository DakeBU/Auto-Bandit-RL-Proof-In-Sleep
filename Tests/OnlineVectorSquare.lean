import BanditRLProof.OnlineVectorSquare
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (project)
noncomputable section
namespace Tests.OnlineVectorSquareCanary

open BanditRL.OnlineSubgradientPolicy

theorem one_plane :
    ‖(0:ℝ)-2‖^2 = ‖(1:ℝ)-2‖^2 + inner ℝ ((2:ℝ) • ((1:ℝ)-2)) ((0:ℝ)-1) + ‖(0:ℝ)-1‖^2 :=
  vector_square_plane 2 1 0

theorem empty_plane (x u z : EuclideanSpace ℝ (Fin 0)) :
    ‖u-z‖^2 = ‖x-z‖^2 + inner ℝ ((2:ℝ) • (x-z)) (u-x) + ‖u-x‖^2 :=
  vector_square_plane z x u

theorem at_target (z : ℕ → ℝ) (t : ℕ) :
    0 ∈ SourceSubdifferential (vectorSquare z t) (z t) := by
  rw [vector_square_support, sub_self, smul_zero]

theorem outside_target :
    (-4:ℝ) ∈ SourceSubdifferential (vectorSquare (fun _ => 2) 0) 0 := by
  rw [vector_square_support]
  norm_num

theorem rejects_zero_boundary :
    (0:ℝ) ∉ SourceSubdifferential (vectorSquare (fun _ => 2) 0) 0 := by
  rw [vector_square_support]
  norm_num

theorem empty_set (z : ℕ → ℝ) :
    curvature (vectorSquare z 2) ∅ 2 :=
  (vector_square_modulus z 2 _ convex_empty).2

theorem unbounded_plane (z : ℕ → EuclideanSpace ℝ (Fin 2)) :
    curvature (vectorSquare z 0) univ 2 :=
  (vector_square_modulus z 0 _ (convex_univ)).2

theorem proper_outside : SourceProper (vectorSquare (fun _ => (9:ℝ)) 3) :=
  (vector_square_modulus _ 3 Set.univ convex_univ).1

end Tests.OnlineVectorSquareCanary
