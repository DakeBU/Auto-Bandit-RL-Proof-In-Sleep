import BanditRLProof.OnlineMatrixNorm
import Mathlib.Tactic

open Set Matrix BanditRL.OnlineLearning.GroupNorm BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
noncomputable section
namespace Tests.OnlineMatrixNormCanary

open BanditRL.OnlineConvex

abbrev Pair := EuclideanSpace ℝ (Fin 2)
def col (x y : ℝ) : Pair := WithLp.toLp 2 ![x,y]
def splitD : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![4,9]
def coupled : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
def skewed : Matrix (Fin 2) (Fin 2) ℝ := !![1,1;-1,1]

theorem split_pos : splitD.PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem split_law : normLaw (fun x : Pair => matrixNorm splitD x) :=
  quadratic_norm_law _ split_pos

theorem negative_scaling (x : Pair) :
    matrixNorm splitD ((-2:ℝ) • x) = 2 * matrixNorm splitD x := by
  simpa using split_law.2.2.1 (-2) x

theorem coupled_pos : coupled.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · unfold Matrix.IsHermitian
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [coupled]
  · intro x hx
    have hp : 0 < (x 0)^2 + (x 1)^2 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]
    rw [star_trivial]
    norm_num [coupled,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
    nlinarith [sq_nonneg (x 0+x 1)]

theorem coupled_factor :
    ∃ S : Matrix (Fin 2) (Fin 2) ℝ, S.PosDef ∧ S*S = coupled :=
  positive_square_factor _ coupled_pos

theorem skewed_value (z : Fin 2 → ℝ) :
    z ⬝ᵥ skewed.mulVec z = (z 0)^2 + (z 1)^2 := by
  norm_num [skewed,Matrix.mulVec,dotProduct,Fin.sum_univ_two]
  ring

theorem skewed_excluded : ¬skewed.PosDef := by
  intro h
  have e := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ => M 0 1) h.isHermitian.eq
  norm_num [skewed] at e

end Tests.OnlineMatrixNormCanary
