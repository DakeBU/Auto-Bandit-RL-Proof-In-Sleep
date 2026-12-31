import BanditRLProof.OnlineLocalMatrix

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.10) and Remark 7.27, including the regularized prefix.
Identify the support and exact chord of each quadratic model and transfer regret to those models.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem matrix_model_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (x g : EuclideanSpace ℝ ι) :
    g ∈ SourceSubdifferential (fun z => (matrixModel A x g z : EReal)) x := by
  intro y
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,inner_sub_right]
  simp only [matrixModel,sub_self,show matrixNorm A 0 = 0 by simp [matrixNorm]]
  linarith [sq_nonneg (matrixNorm A (x-y))]

theorem matrix_square_chord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (p q : EuclideanSpace ℝ ι) (a b : ℝ) (hab : a+b=1) :
    matrixNorm A (a • p + b • q)^2 =
      a * matrixNorm A p^2 + b * matrixNorm A q^2 - a*b*matrixNorm A (p-q)^2 := by
  rw [semidefinite_square A hA,semidefinite_square A hA p,
    semidefinite_square A hA q,semidefinite_square A hA]
  change (a • p.ofLp+b • q.ofLp) ⬝ᵥ A.mulVec (a • p.ofLp+b • q.ofLp) =
    a*(p.ofLp ⬝ᵥ A.mulVec p)+b*(q.ofLp ⬝ᵥ A.mulVec q)-a*b*((p.ofLp-q.ofLp) ⬝ᵥ A.mulVec (p.ofLp-q.ofLp))
  rw [show b=1-a by linarith]
  simp only [mulVec_add,mulVec_sub,mulVec_smul,add_dotProduct,sub_dotProduct,
    smul_dotProduct,dotProduct_add,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ring

theorem matrix_model_chord {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (x g : EuclideanSpace ℝ ι)
    (p q : EuclideanSpace ℝ ι) (a b : ℝ) (hab : a+b=1) :
    matrixModel A x g (a • p+b • q) =
      a * matrixModel A x g p + b * matrixModel A x g q - a*b*matrixNorm A (p-q)^2/2 := by
  have he : x.ofLp - (a • p + b • q).ofLp = a • (x-p).ofLp + b • (x-q).ofLp := by
    change x.ofLp - (a • p.ofLp+b • q.ofLp) = a • (x.ofLp-p.ofLp) + b • (x.ofLp-q.ofLp)
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul]
  unfold matrixModel
  rw [he,matrix_square_chord A hA (x-p) (x-q) a b hab,
    show (x-p).ofLp-(x-q).ofLp=q.ofLp-p.ofLp by
      change x.ofLp-p.ofLp-(x.ofLp-q.ofLp)=q.ofLp-p.ofLp
      abel,semidefinite_reverse A q p,
    inner_add_right,real_inner_smul_right,real_inner_smul_right]
  simp only [WithLp.ofLp_sub]
  ring

theorem matrix_model_transfer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (V : Set (EuclideanSpace ℝ ι)) (f : ℕ → EuclideanSpace ℝ ι → EReal)
    (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι) (t : ℕ)
    (hf : ∀ i < t, SourceProper (f i) ∧ ∀ y ∈ V, (SourceSubdifferential (f i) y).Nonempty)
    (hl : ∀ i < t, matrixLower V (f i) (x i) (g i) (A i))
    (u : EuclideanSpace ℝ ι) (hu : u ∈ V) :
    BanditRL.OnlineLearning.comparatorRegret (fun i z => (f i z).toReal) x u t ≤
      BanditRL.OnlineLearning.comparatorRegret (fun i => matrixModel (A i) (x i) (g i)) x u t := by
  unfold BanditRL.OnlineLearning.comparatorRegret
  rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  exact ((equation_7_10 V (f i) (hf i h).1 (hf i h).2 (x i) (g i) (A i)).mp
    (hl i h)).2.2.2 u hu

end BanditRL.OnlineLearning.Leader
