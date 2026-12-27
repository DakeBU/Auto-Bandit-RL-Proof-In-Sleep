import BanditRLProof.OnlineDualSize
import BanditRLProof.OFULConfidenceEllipsoid
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Prove the existing quadratic size is a real norm and obtain a symmetric positive definite square factor.
-/

open Set Matrix BanditRL.OnlineLearning.GroupNorm BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
noncomputable section
namespace BanditRL.OnlineConvex

theorem quadratic_norm_law {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    normLaw (fun x : EuclideanSpace ℝ ι => matrixNorm A x) := by
  refine ⟨fun _ => Real.sqrt_nonneg _, ?_, ?_, fun x y => matrixNorm_add_le A hA x y⟩
  · intro x
    constructor
    · intro hx
      change matrixNorm A x = 0 at hx
      by_contra hne
      have hvec : x.ofLp ≠ 0 := fun he => hne (by ext i; exact congrFun he i)
      have h := hA.dotProduct_mulVec_pos hvec
      rw [star_trivial, ← matrixNorm_sq A hA, hx] at h
      norm_num at h
    · rintro rfl
      simp [matrixNorm]
  · intro r x
    change Real.sqrt ((r • x.ofLp) ⬝ᵥ A.mulVec (r • x.ofLp)) = |r| * matrixNorm A x
    rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
      ← mul_assoc, ← sq, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]
    rfl

theorem positive_square_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ S : Matrix ι ι ℝ, S.PosDef ∧ S * S = A := by
  exact ⟨CFC.sqrt A, hA.isStrictlyPositive.sqrt.posDef,
    CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg⟩

end BanditRL.OnlineConvex
