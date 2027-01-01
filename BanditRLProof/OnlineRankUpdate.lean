import BanditRLProof.OnlineNewtonGeometry

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 122–123, Lemma 7.29.
Prove the determinant update for two arbitrary vectors and subtract one scaled outer product.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

def slopeMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ μ : ℝ) (g : ℕ → ι → ℝ) (t : ℕ) : Matrix ι ι ℝ :=
  newtonMatrix ρ (fun i => μ • rankOneGram (g i)) t

theorem outer_identity_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) : ((1 : Matrix ι ι ℝ) + vecMulVec u v).det = 1 + v ⬝ᵥ u := by
  have hc : vecMulVec u v = Matrix.replicateCol Unit u * Matrix.replicateRow Unit v := by
    ext i j
    simp [Matrix.mul_apply,vecMulVec]
  rw [hc,Matrix.det_one_add_replicateCol_mul_replicateRow]

theorem det_add_outer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : IsUnit B.det) (u v : ι → ℝ) :
    (B + vecMulVec u v).det = B.det * (1 + v ⬝ᵥ B⁻¹.mulVec u) := by
  have he : B + vecMulVec u v = B * (1 + vecMulVec (B⁻¹.mulVec u) v) := by
    rw [← Matrix.mul_vecMulVec,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_nonsing_inv_cancel_left B _ hB]
  rw [he,Matrix.det_mul,outer_identity_det]

theorem det_remove_gram {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hB : IsUnit B.det) (μ : ℝ) (u : ι → ℝ) :
    (B - μ • rankOneGram u).det = B.det * (1 - μ * (u ⬝ᵥ B⁻¹.mulVec u)) := by
  have he : B - μ • rankOneGram u = B + vecMulVec ((-μ) • u) u := by
    ext i j
    simp [rankOneGram,vecMulVec,sub_eq_add_neg,mul_assoc]
  rw [he,det_add_outer B hB,mulVec_smul,dotProduct_smul,smul_eq_mul,neg_mul,sub_eq_add_neg]

theorem slope_matrix_positive {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 ≤ μ) (g : ℕ → ι → ℝ) (t : ℕ) :
    (slopeMatrix ρ μ g t).PosDef := by
  exact newton_positive hρ _ _ (fun i _ => (rankOneGram_posSemidef (g i)).smul hμ)

end BanditRL.OnlineLearning.Leader
