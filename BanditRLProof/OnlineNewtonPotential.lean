import BanditRLProof.OnlineGramSpectrum

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 122–123, Lemma 7.29.
Sum the charges at the updated inverses and recover the spectral bound for any vector sequence.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem updated_cost_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) =
      1 / μ * ∑ i ∈ range T, (1 - (slopeMatrix ρ μ g i).det / (slopeMatrix ρ μ g (i+1)).det) := by
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← updated_charge_identity hρ hμ g i]
  field_simp

theorem updated_log_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) ≤
      1 / μ * Real.log ((slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det) := by
  have h := Finset.sum_le_sum (s := range T) (fun i _ => updated_charge_log hρ hμ g i)
  rw [← mul_sum,Finset.sum_range_sub (fun j => Real.log (slopeMatrix ρ μ g j).det)] at h
  rw [Real.log_div (slope_matrix_positive hρ hμ.le g T).det_pos.ne'
    (slope_matrix_positive hρ hμ.le g 0).det_pos.ne',one_div,← div_eq_inv_mul]
  exact (le_div_iff₀' hμ).mpr h

theorem lemma_7_29 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) ≤
      1 / μ * ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) := by
  rw [← slope_log_spectrum hρ hμ]
  exact updated_log_bound hρ hμ g T

theorem updated_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (T : ℕ) :
    (∑ i ∈ range T, matrixNorm (slopeMatrix ρ μ g (i+1))⁻¹ (g i)^2) ≤
      1 / μ * ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) := by
  refine le_of_eq_of_le ?_ (lemma_7_29 hρ hμ g T)
  refine sum_congr rfl fun i _ => ?_
  have h := (slope_matrix_positive hρ hμ.le g (i+1)).inv.posSemidef.dotProduct_mulVec_nonneg (g i)
  rw [star_trivial] at h
  exact Real.sq_sqrt h

end BanditRL.OnlineLearning.Leader
