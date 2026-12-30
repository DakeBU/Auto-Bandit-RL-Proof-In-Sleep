import BanditRLProof.OnlineUpdatedCharge

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 122–123, Lemma 7.29.
Compute the determinant ratio using the eigenvalues of the unscaled feature Gram matrix.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem prefix_gram_psd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ℕ → ι → ℝ) (T : ℕ) : (prefixFeatureGram g T).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (prefixFeatureGram_isHermitian g T)
  intro y
  rw [star_trivial,dotProduct_mulVec_eq_quadraticForm]
  exact prefixFeatureGram_quadraticForm_nonneg g T y

theorem shifted_spectrum_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ μ : ℝ) (M : Matrix ι ι ℝ) (hm : M.IsHermitian) :
    (ρ • (1 : Matrix ι ι ℝ) + μ • M).det = ∏ j, (ρ + μ * hm.eigenvalues j) := by
  let D : Matrix ι ι ℝ := diagonal hm.eigenvalues
  let F := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) hm.eigenvectorUnitary
  have hs : M = F D := by
    simpa [F,D,Function.comp_def] using hm.spectral_theorem
  have he : ρ • (1 : Matrix ι ι ℝ) + μ • M =
      F (ρ • (1 : Matrix ι ι ℝ) + μ • D) := by
    rw [map_add,map_smul,map_one,map_smul,← hs]
  have hd : ρ • (1 : Matrix ι ι ℝ) + μ • D =
      diagonal (fun j => ρ + μ * hm.eigenvalues j) := by
    ext i j
    by_cases hij : i = j <;> simp [D,hij]
  rw [he,hd]
  dsimp only [F]
  rw [Unitary.conjStarAlgAut_apply,Matrix.det_mul_comm,← Matrix.mul_assoc,
    Unitary.coe_star_mul_self,Matrix.one_mul,Matrix.det_diagonal]

theorem slope_det_ratio {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det =
      ∏ j, (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) := by
  have hp (t : ℕ) : slopeMatrix ρ μ g t =
      ρ • (1 : Matrix ι ι ℝ) + μ • prefixFeatureGram g t := by
    ext i j
    simp [slopeMatrix,newtonMatrix,Matrix.sum_apply,prefixFeatureGram,
      rankOneGram,Finset.mul_sum]
  have hz : slopeMatrix ρ μ g 0 = ρ • (1 : Matrix ι ι ℝ) := by
    simp [slopeMatrix,newtonMatrix]
  rw [hp T,hz,shifted_spectrum_det ρ μ _ (prefixFeatureGram_isHermitian g T),
    det_smul,det_one,mul_one,show ρ ^ Fintype.card ι = ∏ _j : ι, ρ by simp,
    ← Finset.prod_div_distrib]
  refine prod_congr rfl fun j _ => ?_
  rw [add_div,div_self hρ.ne']

theorem slope_log_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (T : ℕ) :
    Real.log ((slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det) =
      ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) := by
  rw [slope_det_ratio hρ]
  refine Real.log_prod fun j _ => ?_
  have hu : 0 ≤ (prefixFeatureGram_isHermitian g T).eigenvalues j :=
    (prefix_gram_psd g T).eigenvalues_nonneg j
  exact (add_pos_of_pos_of_nonneg zero_lt_one
    (div_nonneg (mul_nonneg hμ.le hu) hρ.le)).ne'

end BanditRL.OnlineLearning.Leader
