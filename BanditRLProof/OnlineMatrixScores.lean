import BanditRLProof.OnlineMatrixNorm

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Map x to Sx and u to the inverse image of u. These transformations identify the two sizes and preserve the entire set of attainable signed scores.
-/

open Set Matrix BanditRL.OnlineLearning.GroupNorm BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
noncomputable section
namespace BanditRL.OnlineConvex

theorem square_push_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosDef) (x : EuclideanSpace ℝ ι) :
    matrixNorm (S * S) x = ‖(WithLp.toLp 2 (S.mulVec x) : EuclideanSpace ℝ ι)‖ := by
  have hs : Sᵀ = S := by
    ext i j
    simpa using congrArg (fun M : Matrix ι ι ℝ => M i j) hS.isHermitian.eq
  have hin (a b : EuclideanSpace ℝ ι) : inner ℝ a b = b.ofLp ⬝ᵥ a.ofLp :=
    (EuclideanSpace.inner_eq_star_dotProduct a b).trans (by rw [star_trivial])
  rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, hin]
  change matrixNorm (S*S) x = Real.sqrt (S.mulVec x ⬝ᵥ S.mulVec x)
  unfold matrixNorm
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]

theorem square_pull_norm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosDef) (u : EuclideanSpace ℝ ι) :
    matrixNorm (S * S)⁻¹ u = ‖(WithLp.toLp 2 (S⁻¹.mulVec u) : EuclideanSpace ℝ ι)‖ := by
  rw [Matrix.mul_inv_rev]
  exact square_push_norm _ hS.inv u

theorem square_push_pairing {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Matrix ι ι ℝ) (hS : S.PosDef) (u : EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι) :
    inner ℝ u x =
      inner ℝ (WithLp.toLp 2 (S⁻¹.mulVec u) : EuclideanSpace ℝ ι)
        (WithLp.toLp 2 (S.mulVec x) : EuclideanSpace ℝ ι) := by
  have hs : Sᵀ = S := by
    ext i j
    simpa using congrArg (fun M : Matrix ι ι ℝ => M i j) hS.isHermitian.eq
  have hin (a b : EuclideanSpace ℝ ι) : inner ℝ a b = b.ofLp ⬝ᵥ a.ofLp :=
    (EuclideanSpace.inner_eq_star_dotProduct a b).trans (by rw [star_trivial])
  rw [hin,hin]
  change x.ofLp ⬝ᵥ u.ofLp = S.mulVec x ⬝ᵥ S⁻¹.mulVec u
  rw [← Matrix.vecMul_transpose S x.ofLp, hs, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),
    Matrix.one_mulVec]

theorem quadratic_unit_scores {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A S : Matrix ι ι ℝ) (hS : S.PosDef) (he : S * S = A)
    (u : EuclideanSpace ℝ ι) :
    (fun x : EuclideanSpace ℝ ι => inner ℝ u x) '' {x : EuclideanSpace ℝ ι | matrixNorm A x ≤ 1} =
      (fun y : EuclideanSpace ℝ ι => inner ℝ (WithLp.toLp 2 (S⁻¹.mulVec u) : EuclideanSpace ℝ ι) y) ''
        {y : EuclideanSpace ℝ ι | ‖y‖ ≤ 1} := by
  subst A
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    change matrixNorm (S * S) x ≤ 1 at hx
    rw [square_push_norm S hS] at hx
    exact ⟨_,hx,(square_push_pairing S hS u x).symm⟩
  · rintro ⟨y,hy,rfl⟩
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (S⁻¹.mulVec y)
    have hp : (WithLp.toLp 2 (S.mulVec x) : EuclideanSpace ℝ ι) = y := by
      simp only [x, Matrix.mulVec_mulVec,
        Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS.isUnit),
        Matrix.one_mulVec, WithLp.toLp_ofLp]
    refine ⟨x,?_,?_⟩
    · change matrixNorm (S*S) x ≤ 1
      rw [square_push_norm S hS, hp]
      exact hy
    · simpa only [hp] using square_push_pairing S hS u x

end BanditRL.OnlineConvex
