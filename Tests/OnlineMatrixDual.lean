import BanditRLProof.OnlineMatrixDual
import Tests.OnlineMatrixNorm
import Tests.OnlineMatrixScores
import Mathlib.Tactic

open Set Matrix BanditRL.OnlineLearning.GroupNorm BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
noncomputable section
namespace Tests.OnlineMatrixDualCanary

open BanditRL.OnlineConvex Tests.OnlineMatrixNormCanary Tests.OnlineMatrixScoresCanary

theorem diagonal_result (u : Pair) :
    dualSize (fun x : Pair => matrixNorm splitD x) u = matrixNorm splitD⁻¹ u :=
  example4_19 _ split_pos u

theorem nontrivial_dual (u : Pair) :
    dualSize (fun x : Pair => matrixNorm coupled x) u = matrixNorm coupled⁻¹ u :=
  example4_19 _ coupled_pos u

theorem zero_dual :
    dualSize (fun x : Pair => matrixNorm coupled x) 0 = 0 := by
  rw [nontrivial_dual]
  simp [matrixNorm]

theorem scalar_dual :
    dualSize (fun x : EuclideanSpace ℝ Unit => matrixNorm (diagonal (fun _ : Unit => (4:ℝ))) x)
        (WithLp.toLp 2 (fun _ : Unit => (6:ℝ))) = 3 := by
  rw [example4_19 _ (Matrix.PosDef.diagonal (fun _ => by norm_num))]
  unfold matrixNorm
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num [Matrix.inv_diagonal,dotProduct,Matrix.mulVec]) (by norm_num)).mpr
  norm_num [Matrix.inv_diagonal,dotProduct,Matrix.mulVec]

theorem dimension_zero (u : EuclideanSpace ℝ Empty) :
    dualSize (fun x : EuclideanSpace ℝ Empty => matrixNorm (1 : Matrix Empty Empty ℝ) x) u = 0 := by
  rw [example4_19 _ Matrix.PosDef.one]
  simp [matrixNorm,dotProduct]

theorem true_maximum (u : Pair) :
    IsGreatest ((fun x : Pair => inner ℝ u x) '' {x : Pair | matrixNorm coupled x ≤ 1})
      (Real.sqrt (u ⬝ᵥ coupled⁻¹.mulVec u)) :=
  quadratic_dual_max _ coupled_pos u

theorem zero_maximum :
    IsGreatest ((fun x : Pair => inner ℝ (0:Pair) x) '' {x : Pair | matrixNorm coupled x ≤ 1}) 0 := by
  simpa using true_maximum 0

end Tests.OnlineMatrixDualCanary
