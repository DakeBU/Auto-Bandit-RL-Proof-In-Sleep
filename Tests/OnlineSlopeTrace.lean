import BanditRLProof.OnlineSlopeTrace

namespace Tests.OnlineSlopeTraceCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

theorem verify_slope_spectrum_nonneg_line
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) (j : (Fin 1)) :
    0 ≤ slopeSpectrum g T j :=
  @slope_spectrum_nonneg (Fin 1) _ _ g T j

theorem verify_slope_spectrum_nonneg_plane
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) (j : (Fin 2)) :
    0 ≤ slopeSpectrum g T j :=
  @slope_spectrum_nonneg (Fin 2) _ _ g T j

theorem verify_slope_spectrum_trace_line
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    ∑ j, slopeSpectrum g T j = ∑ i ∈ range T, ‖g i‖^2 :=
  @slope_spectrum_trace (Fin 1) _ _ g T

theorem verify_slope_spectrum_trace_plane
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    ∑ j, slopeSpectrum g T j = ∑ i ∈ range T, ‖g i‖^2 :=
  @slope_spectrum_trace (Fin 2) _ _ g T

theorem verify_slope_spectrum_le_line
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    ∑ j, slopeSpectrum g T j ≤ T * L^2 :=
  @slope_spectrum_le (Fin 1) _ _ g T L hb

theorem verify_slope_spectrum_le_plane
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) {L : ℝ} (hb : ∀ i < T, ‖g i‖ ≤ L) :
    ∑ j, slopeSpectrum g T j ≤ T * L^2 :=
  @slope_spectrum_le (Fin 2) _ _ g T L hb

theorem verify_slope_trace_zero_line
    (g : ℕ → EuclideanSpace ℝ (Fin 1)) (T : ℕ) :
    (∑ j, slopeSpectrum g T j) = 0 ↔ ∀ i < T, g i = 0 :=
  @slope_trace_zero (Fin 1) _ _ g T

theorem verify_slope_trace_zero_plane
    (g : ℕ → EuclideanSpace ℝ (Fin 2)) (T : ℕ) :
    (∑ j, slopeSpectrum g T j) = 0 ↔ ∀ i < T, g i = 0 :=
  @slope_trace_zero (Fin 2) _ _ g T

end Tests.OnlineSlopeTraceCanary
