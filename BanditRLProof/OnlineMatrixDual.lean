import BanditRLProof.OnlineMatrixScores

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Prove Example 4.19 with the existing Euclidean dual and recover a genuine maximum on the original closed unit ball.
-/

open Set Matrix BanditRL.OnlineLearning.GroupNorm BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
noncomputable section
namespace BanditRL.OnlineConvex

theorem example4_19 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    dualSize (fun x : EuclideanSpace ℝ ι => matrixNorm A x) u = matrixNorm A⁻¹ u := by
  obtain ⟨S,hS,rfl⟩ := positive_square_factor A hA
  rw [square_pull_norm S hS, ← euclidean_dual]
  unfold dualSize supportValue
  rw [quadratic_unit_scores _ S hS rfl]

theorem quadratic_dual_max {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) (u : EuclideanSpace ℝ ι) :
    IsGreatest ((fun x : EuclideanSpace ℝ ι => inner ℝ u x) '' {x : EuclideanSpace ℝ ι | matrixNorm A x ≤ 1})
      (Real.sqrt (u ⬝ᵥ A⁻¹.mulVec u)) := by
  have hp := quadratic_norm_law A hA
  obtain ⟨⟨v,hv,he⟩,hn,hb⟩ := dual_bounds hp u
  change IsGreatest _ (matrixNorm A⁻¹ u)
  rw [← example4_19 A hA]
  refine ⟨⟨v,hv,he⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (le_abs_self _).trans ((hb x).trans (mul_le_of_le_one_right hn hx))

end BanditRL.OnlineConvex
