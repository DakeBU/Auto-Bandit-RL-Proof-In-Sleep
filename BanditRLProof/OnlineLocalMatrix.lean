import BanditRLProof.OnlineMatrixDual
import BanditRLProof.OnlineNormCurvature
import BanditRLProof.OnlineLearningRegret
import BanditRLProof.OnlineSubgradientBasic

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.10) and Remark 7.27, including the regularized prefix.
Read the local matrix condition at one selected support, allowing a singular matrix that depends on the point and slope.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def matrixLower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal)
    (x g : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) : Prop :=
  x ∈ V ∧ g ∈ SourceSubdifferential f x ∧ A.PosSemidef ∧ ∀ y ∈ V,
    f x + ((inner ℝ g (y-x) + matrixNorm A (x-y)^2 / 2 : ℝ) : EReal) ≤ f y

def matrixModel {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x g z : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ g z + matrixNorm A (x-z)^2 / 2

theorem semidefinite_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (x : EuclideanSpace ℝ ι) :
    matrixNorm A x ^ 2 = x.ofLp ⬝ᵥ A.mulVec x := by
  have h := hA.dotProduct_mulVec_nonneg x.ofLp
  rw [star_trivial] at h
  exact Real.sq_sqrt h

theorem semidefinite_reverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    matrixNorm A (x-y) = matrixNorm A (y-x) := by
  rw [show x.ofLp-y.ofLp = -(y.ofLp-x.ofLp) by abel]
  change Real.sqrt ((-(y-x).ofLp) ⬝ᵥ A.mulVec (-(y-x).ofLp)) = _
  rw [mulVec_neg,neg_dotProduct,dotProduct_neg,neg_neg]
  rfl

theorem equation_7_10 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal)
    (hf : SourceProper f) (hs : ∀ y ∈ V, (SourceSubdifferential f y).Nonempty)
    (x g : EuclideanSpace ℝ ι) (A : Matrix ι ι ℝ) :
    matrixLower V f x g A ↔
      x ∈ V ∧ g ∈ SourceSubdifferential f x ∧ A.PosSemidef ∧ ∀ y ∈ V,
      (f x).toReal - (f y).toReal ≤ matrixModel A x g x - matrixModel A x g y := by
  have he (y) (hy : y ∈ V) : ((f y).toReal : EReal) = f y := by
    obtain ⟨u,hu⟩ := hs y hy
    exact EReal.coe_toReal (ne_of_lt (subgradient_point_finite f hf y u hu)) (hf.1 y)
  unfold matrixLower
  refine and_congr_right fun hx => and_congr_right fun _ => and_congr_right fun _ => ?_
  refine forall_congr' fun y => forall_congr' fun hy => ?_
  rw [← he x hx,← he y hy,← EReal.coe_add,EReal.coe_le_coe_iff,inner_sub_right]
  simp only [EReal.toReal_coe,matrixModel,sub_self,show matrixNorm A 0 = 0 by simp [matrixNorm]]
  constructor <;> intro h <;> linarith

theorem zero_local_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : EuclideanSpace ℝ ι → EReal)
    (x g : EuclideanSpace ℝ ι) (hx : x ∈ V) (hg : g ∈ SourceSubdifferential f x) :
    matrixLower V f x g 0 := by
  refine ⟨hx,hg,PosSemidef.zero,?_⟩
  intro y _
  simpa [matrixNorm] using hg y

end BanditRL.OnlineLearning.Leader
