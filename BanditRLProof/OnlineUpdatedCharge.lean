import BanditRLProof.OnlineRankUpdate

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 122–123, Lemma 7.29.
Express a charge using consecutive determinants and bound it with a logarithmic increment.
-/

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem slope_det_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (t : ℕ) :
    (slopeMatrix ρ μ g t).det = (slopeMatrix ρ μ g (t+1)).det *
      (1 - μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t))) := by
  have hp := slope_matrix_positive hρ hμ.le g (t+1)
  have he : slopeMatrix ρ μ g (t+1) - μ • rankOneGram (g t) = slopeMatrix ρ μ g t := by
    rw [slopeMatrix,newton_matrix_succ,add_sub_cancel_right]
    rfl
  rw [← he,det_remove_gram _ (isUnit_iff_ne_zero.mpr hp.det_pos.ne')]

theorem updated_charge_identity {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (t : ℕ) :
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) =
      1 - (slopeMatrix ρ μ g t).det / (slopeMatrix ρ μ g (t+1)).det := by
  have hp := (slope_matrix_positive hρ hμ.le g (t+1)).det_pos
  rw [slope_det_step hρ hμ g t]
  field_simp
  ring

theorem updated_charge_range {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (t : ℕ) :
    0 ≤ μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) ∧
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) < 1 := by
  have hp := slope_matrix_positive hρ hμ.le g (t+1)
  refine ⟨mul_nonneg hμ.le ?_,?_⟩
  · simpa only [star_trivial] using hp.inv.posSemidef.dotProduct_mulVec_nonneg (g t)
  · rw [updated_charge_identity hρ hμ]
    exact sub_lt_self _ (div_pos (slope_matrix_positive hρ hμ.le g t).det_pos hp.det_pos)

theorem updated_charge_log {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → ι → ℝ) (t : ℕ) :
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) ≤
      Real.log (slopeMatrix ρ μ g (t+1)).det - Real.log (slopeMatrix ρ μ g t).det := by
  have hp := (slope_matrix_positive hρ hμ.le g t).det_pos
  have hq := (slope_matrix_positive hρ hμ.le g (t+1)).det_pos
  have h := Real.log_le_sub_one_of_pos (div_pos hp hq)
  rw [Real.log_div hp.ne' hq.ne'] at h
  rw [updated_charge_identity hρ hμ]
  linarith only [h]

end BanditRL.OnlineLearning.Leader
