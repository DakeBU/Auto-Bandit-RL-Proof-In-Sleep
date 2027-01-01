import BanditRLProof.OnlineGramSpectrum
import Tests.OnlineRankUpdate
import Tests.OnlineUpdatedCharge

namespace Tests.OnlineGramSpectrumCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineRankUpdateCanary
open Tests.OnlineUpdatedChargeCanary

theorem gram_positive_empty
    (g : ℕ → (Fin 0) → ℝ) (T : ℕ) : (prefixFeatureGram g T).PosSemidef :=
  @prefix_gram_psd (Fin 0) _ _ g T

theorem gram_positive_plane
    (g : ℕ → (Fin 2) → ℝ) (T : ℕ) : (prefixFeatureGram g T).PosSemidef :=
  @prefix_gram_psd (Fin 2) _ _ g T

theorem shifted_eigenvalues_empty
    (ρ μ : ℝ) (M : Matrix (Fin 0) (Fin 0) ℝ) (hm : M.IsHermitian) :
    (ρ • (1 : Matrix (Fin 0) (Fin 0) ℝ) + μ • M).det = ∏ j, (ρ + μ * hm.eigenvalues j) :=
  @shifted_spectrum_det (Fin 0) _ _ ρ μ M hm

theorem shifted_eigenvalues_plane
    (ρ μ : ℝ) (M : Matrix (Fin 2) (Fin 2) ℝ) (hm : M.IsHermitian) :
    (ρ • (1 : Matrix (Fin 2) (Fin 2) ℝ) + μ • M).det = ∏ j, (ρ + μ * hm.eigenvalues j) :=
  @shifted_spectrum_det (Fin 2) _ _ ρ μ M hm

theorem normalized_product_empty
    {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ) (g : ℕ → (Fin 0) → ℝ) (T : ℕ) :
    (slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det =
      ∏ j, (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @slope_det_ratio (Fin 0) _ _ ρ hρ μ g T

theorem normalized_product_plane
    {ρ : ℝ} (hρ : 0 < ρ) (μ : ℝ) (g : ℕ → (Fin 2) → ℝ) (T : ℕ) :
    (slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det =
      ∏ j, (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @slope_det_ratio (Fin 2) _ _ ρ hρ μ g T

theorem log_spectrum_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (T : ℕ) :
    Real.log ((slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det) =
      ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @slope_log_spectrum (Fin 0) _ _ ρ μ hρ hμ g T

theorem log_spectrum_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (T : ℕ) :
    Real.log ((slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det) =
      ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @slope_log_spectrum (Fin 2) _ _ ρ μ hρ hμ g T

end Tests.OnlineGramSpectrumCanary
