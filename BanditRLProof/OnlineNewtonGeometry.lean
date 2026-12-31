import BanditRLProof.OnlineMatrixSurrogate

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 121, Equation (7.10) and Remark 7.27, including the regularized prefix.
Show that the accumulated matrix defines a norm, obtain its dual and prove unit curvature in that norm.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def newtonMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  ρ • (1 : Matrix ι ι ℝ) + ∑ i ∈ range t, A i

theorem newton_matrix_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : ℝ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ) :
    newtonMatrix ρ A (t+1) = newtonMatrix ρ A t + A t := by
  rw [newtonMatrix,newtonMatrix,sum_range_succ,add_assoc]

theorem newton_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) :
    (newtonMatrix ρ A t).PosDef := by
  induction t with
  | zero =>
    simpa [newtonMatrix] using (Matrix.PosDef.one (n := ι) (R := ℝ)).smul hρ
  | succ t ih =>
    rw [newton_matrix_succ]
    exact (ih (fun i hi => hA i (Nat.lt_succ_of_lt hi))).add_posSemidef (hA t (by omega))

theorem matrix_half_curvature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    normCurvature (fun z : EuclideanSpace ℝ ι => matrixNorm A z)
      (fun z => ((matrixNorm A z^2 / 2 : ℝ) : EReal)) Set.univ 1 := by
  have hp := quadratic_norm_law A hA
  let f := fun z : EuclideanSpace ℝ ι => ((matrixNorm A z^2 / 2 : ℝ) : EReal)
  have hf : SourceProper f := ⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩
  have hd : Set.univ ⊆ effectiveDomain f := fun _ _ => EReal.coe_lt_top _
  apply (curvature_real_iff hp hf zero_le_one hd convex_univ).mpr
  intro p _ q _ a _ _
  simp only [f,EReal.toReal_coe,WithLp.ofLp_sub,WithLp.ofLp_add,WithLp.ofLp_smul]
  rw [matrix_square_chord A hA.posSemidef p q a (1-a) (by ring)]
  exact le_of_eq (by ring)

theorem remark_7_27 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (A : ℕ → Matrix ι ι ℝ) (t : ℕ)
    (hA : ∀ i < t, (A i).PosSemidef) :
    let S := newtonMatrix ρ A t
    let p := fun z : EuclideanSpace ℝ ι => matrixNorm S z
    normLaw p ∧ normCurvature p (fun z => ((p z^2 / 2 : ℝ) : EReal)) Set.univ 1 ∧
      ∀ g, dualSize p g = matrixNorm S⁻¹ g := by
  intro S p
  have h : S.PosDef := newton_positive hρ A t hA
  exact ⟨quadratic_norm_law S h,matrix_half_curvature S h,example4_19 S h⟩

end BanditRL.OnlineLearning.Leader
