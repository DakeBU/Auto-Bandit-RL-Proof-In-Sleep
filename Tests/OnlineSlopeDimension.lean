import BanditRLProof.OnlineSlopeDimension
import Tests.OnlineSlopeTrace
import Tests.OnlineSpectralMean

namespace Tests.OnlineSlopeDimensionCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineSlopeTraceCanary
open Tests.OnlineSpectralMeanCanary

theorem verify_spectral_energy_bound_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hd : 0 < Fintype.card (Fin 1))
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    slopeLogSum ρ μ g T ≤
      (Fintype.card (Fin 1) : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / ((Fintype.card (Fin 1) : ℝ) * ρ)) :=
  @spectral_energy_bound (Fin 1) _ _ ρ μ hρ hμ hd g T

theorem verify_spectral_energy_bound_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hd : 0 < Fintype.card (Fin 2))
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    slopeLogSum ρ μ g T ≤
      (Fintype.card (Fin 2) : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / ((Fintype.card (Fin 2) : ℝ) * ρ)) :=
  @spectral_energy_bound (Fin 2) _ _ ρ μ hρ hμ hd g T

theorem verify_spectral_positive_count_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ)
    (hne : ∃ i < T, g i ≠ 0) :
    slopeLogSum ρ μ g T ≤
      ((positiveModes g T).card : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / (((positiveModes g T).card : ℝ) * ρ)) :=
  @spectral_positive_count (Fin 1) _ _ ρ μ hρ hμ g T hne

theorem verify_spectral_positive_count_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ)
    (hne : ∃ i < T, g i ≠ 0) :
    slopeLogSum ρ μ g T ≤
      ((positiveModes g T).card : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / (((positiveModes g T).card : ℝ) * ρ)) :=
  @spectral_positive_count (Fin 2) _ _ ρ μ hρ hμ g T hne

theorem verify_spectral_dimension_bound_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hd : 0 < Fintype.card (Fin 1))
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    slopeLogSum ρ μ g T ≤
      (Fintype.card (Fin 1) : ℝ) * Real.log (1 + μ * T * L^2 / ((Fintype.card (Fin 1) : ℝ) * ρ)) :=
  @spectral_dimension_bound (Fin 1) _ _ ρ μ hρ hμ hd g T L hb

theorem verify_spectral_dimension_bound_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (hd : 0 < Fintype.card (Fin 2))
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    slopeLogSum ρ μ g T ≤
      (Fintype.card (Fin 2) : ℝ) * Real.log (1 + μ * T * L^2 / ((Fintype.card (Fin 2) : ℝ) * ρ)) :=
  @spectral_dimension_bound (Fin 2) _ _ ρ μ hρ hμ hd g T L hb

theorem verify_spectrum_cost_zero_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    slopeLogSum ρ μ g T = 0 ↔ ∀ i < T, g i = 0 :=
  @spectrum_cost_zero (Fin 1) _ _ ρ μ hρ hμ g T

theorem verify_spectrum_cost_zero_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    slopeLogSum ρ μ g T = 0 ↔ ∀ i < T, g i = 0 :=
  @spectrum_cost_zero (Fin 2) _ _ ρ μ hρ hμ g T

end Tests.OnlineSlopeDimensionCanary
