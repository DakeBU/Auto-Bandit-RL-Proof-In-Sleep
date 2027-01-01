import BanditRLProof.OnlineNewtonGeometry

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.10) and Remark 7.27, including the regularized prefix.
Recover the curvature of the regularized sum in its own changing norm, including the empty prefix.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def newtonPrefix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A : ℕ → Matrix ι ι ℝ) (x g : ℕ → EuclideanSpace ℝ ι)
    (t : ℕ) (z : EuclideanSpace ℝ ι) : ℝ :=
  ρ / 2 * ‖z‖^2 + ∑ i ∈ range t, matrixModel (A i) (x i) (g i) z

theorem newton_square {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) (z : EuclideanSpace ℝ ι) :
    matrixNorm (newtonMatrix ρ A t) z^2 =
      ρ * ‖z‖^2 + ∑ i ∈ range t, matrixNorm (A i) z^2 := by
  induction t with
  | zero =>
    have hin : z.ofLp ⬝ᵥ z.ofLp = ‖z‖^2 := by
      have hi : inner ℝ z z = z.ofLp ⬝ᵥ z.ofLp :=
        (EuclideanSpace.inner_eq_star_dotProduct z z).trans (by rw [star_trivial])
      exact hi.symm.trans (real_inner_self_eq_norm_sq z)
    rw [semidefinite_square _ (newton_positive hρ A 0 hA).posSemidef]
    simp only [newtonMatrix,range_zero,sum_empty,add_zero,smul_mulVec,one_mulVec,
      dotProduct_smul,smul_eq_mul,hin]
  | succ t ih =>
    have hh : ∀ i < t, (A i).PosSemidef := fun i hi => hA i (by omega)
    rw [semidefinite_square _ (newton_positive hρ A (t+1) hA).posSemidef,
      newton_matrix_succ,add_mulVec,dotProduct_add,← semidefinite_square _ (newton_positive hρ A t hh).posSemidef z,
      ← semidefinite_square _ (hA t (by omega)) z,ih hh,sum_range_succ,add_assoc]

theorem newton_prefix_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ)
    (x g : ℕ → EuclideanSpace ℝ ι) (z : EuclideanSpace ℝ ι) :
    newtonPrefix ρ A x g (t+1) z = newtonPrefix ρ A x g t z + matrixModel (A t) (x t) (g t) z := by
  rw [newtonPrefix,newtonPrefix,sum_range_succ,add_assoc]

theorem newton_prefix_chord {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef)
    (x g : ℕ → EuclideanSpace ℝ ι)
    (p q : EuclideanSpace ℝ ι) (a b : ℝ) (hab : a+b=1) :
    newtonPrefix ρ A x g t (a • p+b • q) =
      a * newtonPrefix ρ A x g t p + b * newtonPrefix ρ A x g t q -
        a*b*matrixNorm (newtonMatrix ρ A t) (p-q)^2/2 := by
  induction t with
  | zero =>
    rw [← WithLp.ofLp_sub 2 p q, newton_square hρ A 0 hA (p-q)]
    simp only [newtonPrefix,range_zero,sum_empty,add_zero]
    have h : ‖a • p+b • q‖^2 = a*‖p‖^2+b*‖q‖^2-a*b*‖p-q‖^2 := by
      rw [show b=1-a by linarith,← real_inner_self_eq_norm_sq (a • p+(1-a) • q),norm_sub_sq_real]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
        real_inner_comm q p]
      simp only [real_inner_self_eq_norm_sq]
      ring
    rw [h]
    ring
  | succ t ih =>
    have hh : ∀ i < t, (A i).PosSemidef := fun i hi => hA i (by omega)
    have hstep : matrixNorm (newtonMatrix ρ A (t+1)) (p-q)^2 =
        matrixNorm (newtonMatrix ρ A t) (p-q)^2 + matrixNorm (A t) (p-q)^2 := by
      simp only [← WithLp.ofLp_sub 2 p q]
      rw [newton_square hρ A _ hA (p-q),newton_square hρ A _ hh (p-q),sum_range_succ,add_assoc]
    rw [newton_prefix_succ,newton_prefix_succ ρ A t x g p,newton_prefix_succ ρ A t x g q,
      ih hh,matrix_model_chord _ (hA t (by omega)) _ _ p q a b hab,hstep]
    ring

theorem newton_prefix_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef)
    (x g : ℕ → EuclideanSpace ℝ ι) (V : Set (EuclideanSpace ℝ ι)) (hV : Convex ℝ V) :
    normCurvature (fun z : EuclideanSpace ℝ ι => matrixNorm (newtonMatrix ρ A t) z)
      (fun z => (newtonPrefix ρ A x g t z : EReal)) V 1 := by
  have hp := (remark_7_27 hρ A t hA).1
  let f := fun z => (newtonPrefix ρ A x g t z : EReal)
  have hf : SourceProper f := ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : V ⊆ effectiveDomain f := fun _ _ => EReal.coe_lt_top _
  apply (curvature_real_iff hp hf zero_le_one hd hV).mpr
  intro p _ q _ a _ _
  simp only [f,EReal.toReal_coe,WithLp.ofLp_sub]
  rw [newton_prefix_chord hρ A t hA x g p q a (1-a) (by ring)]
  exact le_of_eq (by ring)

end BanditRL.OnlineLearning.Leader
