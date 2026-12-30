import BanditRLProof.OnlineSpectralMean
import Tests.OnlineSlopeTrace

namespace Tests.OnlineSpectralMeanCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineSlopeTraceCanary

theorem verify_log_arithmetic_mean_line
    (s : Finset (Fin 1)) (hs : s.Nonempty) (y : (Fin 1) → ℝ) (hy : ∀ j ∈ s, 0 < y j) :
    ∑ j ∈ s, Real.log (y j) ≤ (s.card : ℝ) * Real.log ((∑ j ∈ s, y j) / s.card) :=
  @log_arithmetic_mean (Fin 1) _ _ s hs y hy

theorem verify_log_arithmetic_mean_plane
    (s : Finset (Fin 2)) (hs : s.Nonempty) (y : (Fin 2) → ℝ) (hy : ∀ j ∈ s, 0 < y j) :
    ∑ j ∈ s, Real.log (y j) ≤ (s.card : ℝ) * Real.log ((∑ j ∈ s, y j) / s.card) :=
  @log_arithmetic_mean (Fin 2) _ _ s hs y hy

theorem verify_log_shift_mean_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (s : Finset (Fin 1)) (hs : s.Nonempty) (a : (Fin 1) → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) :
    ∑ j ∈ s, Real.log (1 + μ * a j / ρ) ≤
      (s.card : ℝ) * Real.log (1 + μ * (∑ j ∈ s, a j) / ((s.card : ℝ) * ρ)) :=
  @log_shift_mean (Fin 1) _ _ ρ μ hρ hμ s hs a ha

theorem verify_log_shift_mean_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (s : Finset (Fin 2)) (hs : s.Nonempty) (a : (Fin 2) → ℝ) (ha : ∀ j ∈ s, 0 ≤ a j) :
    ∑ j ∈ s, Real.log (1 + μ * a j / ρ) ≤
      (s.card : ℝ) * Real.log (1 + μ * (∑ j ∈ s, a j) / ((s.card : ℝ) * ρ)) :=
  @log_shift_mean (Fin 2) _ _ ρ μ hρ hμ s hs a ha

theorem verify_spectral_subset_bound_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) (s : Finset (Fin 1)) (hs : s.Nonempty)
    (hz : ∀ j, j ∉ s → slopeSpectrum g T j = 0) :
    slopeLogSum ρ μ g T ≤
      (s.card : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / ((s.card : ℝ) * ρ)) :=
  @spectral_subset_bound (Fin 1) _ _ ρ μ hρ hμ g T s hs hz

theorem verify_spectral_subset_bound_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ)
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) (s : Finset (Fin 2)) (hs : s.Nonempty)
    (hz : ∀ j, j ∉ s → slopeSpectrum g T j = 0) :
    slopeLogSum ρ μ g T ≤
      (s.card : ℝ) * Real.log (1 + μ * (∑ i ∈ range T, ‖g i‖^2) / ((s.card : ℝ) * ρ)) :=
  @spectral_subset_bound (Fin 2) _ _ ρ μ hρ hμ g T s hs hz

theorem verify_spectral_linear_bound_line
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    slopeLogSum ρ μ g T ≤ μ * (∑ i ∈ range T, ‖g i‖^2) / ρ :=
  @spectral_linear_bound (Fin 1) _ _ ρ μ hρ hμ g T

theorem verify_spectral_linear_bound_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    slopeLogSum ρ μ g T ≤ μ * (∑ i ∈ range T, ‖g i‖^2) / ρ :=
  @spectral_linear_bound (Fin 2) _ _ ρ μ hρ hμ g T

end Tests.OnlineSpectralMeanCanary
