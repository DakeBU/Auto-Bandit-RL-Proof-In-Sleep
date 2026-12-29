import BanditRLProof.OnlineMatrixScores
import Tests.OnlineMatrixNorm
import Mathlib.Tactic

open Set BanditRL.OnlineLearning.GroupNorm BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
noncomputable section
namespace Tests.OnlineMatrixScoresCanary

open BanditRL.OnlineConvex Tests.OnlineMatrixNormCanary

theorem push_coupled (z : Pair) :
    matrixNorm (coupled * coupled) z =
      ‖(WithLp.toLp 2 (coupled.mulVec z) : Pair)‖ :=
  square_push_norm _ coupled_pos z

theorem pull_coupled (z : Pair) :
    matrixNorm (coupled * coupled)⁻¹ z =
      ‖(WithLp.toLp 2 (coupled⁻¹.mulVec z) : Pair)‖ :=
  square_pull_norm _ coupled_pos z

theorem negative_score :
    inner ℝ (WithLp.toLp 2 (coupled⁻¹.mulVec (col 1 0)) : Pair)
      (WithLp.toLp 2 (coupled.mulVec (col (-2) 0)) : Pair) = -2 := by
  rw [← square_push_pairing coupled coupled_pos (col 1 0) (col (-2) 0)]
  have q := EuclideanSpace.inner_eq_star_dotProduct (col 1 0) (col (-2) 0)
  exact q.trans (by norm_num [col,dotProduct,Fin.sum_univ_two])

theorem equality_of_images (u : Pair) :
    (fun x : Pair => inner ℝ u x) '' {x : Pair | matrixNorm (coupled * coupled) x ≤ 1} =
      (fun y : Pair => inner ℝ (WithLp.toLp 2 (coupled⁻¹.mulVec u) : Pair) y) ''
        {y : Pair | ‖y‖ ≤ 1} :=
  quadratic_unit_scores _ coupled coupled_pos rfl u

theorem zero_image :
    (fun x : Pair => inner ℝ (0 : Pair) x) '' {x : Pair | matrixNorm coupled x ≤ 1} = {0} := by
  ext y
  constructor
  · rintro ⟨x,_,rfl⟩
    simp
  · rintro rfl
    refine ⟨0,?_,by simp⟩
    change matrixNorm coupled 0 ≤ 1
    simp [matrixNorm]

end Tests.OnlineMatrixScoresCanary
