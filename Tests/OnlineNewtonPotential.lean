import BanditRLProof.OnlineNewtonPotential
import Tests.OnlineRankUpdate
import Tests.OnlineUpdatedCharge
import Tests.OnlineGramSpectrum

namespace Tests.OnlineNewtonPotentialCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineRankUpdateCanary
open Tests.OnlineUpdatedChargeCanary
open Tests.OnlineGramSpectrumCanary

theorem exact_sum_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) =
      1 / μ * ∑ i ∈ range T, (1 - (slopeMatrix ρ μ g i).det / (slopeMatrix ρ μ g (i+1)).det) :=
  @updated_cost_sum (Fin 0) _ _ ρ μ hρ hμ g T

theorem exact_sum_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) =
      1 / μ * ∑ i ∈ range T, (1 - (slopeMatrix ρ μ g i).det / (slopeMatrix ρ μ g (i+1)).det) :=
  @updated_cost_sum (Fin 2) _ _ ρ μ hρ hμ g T

theorem telescoping_cost_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) ≤
      1 / μ * Real.log ((slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det) :=
  @updated_log_bound (Fin 0) _ _ ρ μ hρ hμ g T

theorem telescoping_cost_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) ≤
      1 / μ * Real.log ((slopeMatrix ρ μ g T).det / (slopeMatrix ρ μ g 0).det) :=
  @updated_log_bound (Fin 2) _ _ ρ μ hρ hμ g T

theorem spectrum_bound_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) ≤
      1 / μ * ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @lemma_7_29 (Fin 0) _ _ ρ μ hρ hμ g T

theorem spectrum_bound_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, (g i ⬝ᵥ (slopeMatrix ρ μ g (i+1))⁻¹.mulVec (g i))) ≤
      1 / μ * ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @lemma_7_29 (Fin 2) _ _ ρ μ hρ hμ g T

theorem inverse_norm_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, matrixNorm (slopeMatrix ρ μ g (i+1))⁻¹ (g i)^2) ≤
      1 / μ * ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @updated_norm_bound (Fin 0) _ _ ρ μ hρ hμ g T

theorem inverse_norm_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (T : ℕ) :
    (∑ i ∈ range T, matrixNorm (slopeMatrix ρ μ g (i+1))⁻¹ (g i)^2) ≤
      1 / μ * ∑ j, Real.log (1 + μ * (prefixFeatureGram_isHermitian g T).eigenvalues j / ρ) :=
  @updated_norm_bound (Fin 2) _ _ ρ μ hρ hμ g T

end Tests.OnlineNewtonPotentialCanary
