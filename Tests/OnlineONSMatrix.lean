import BanditRLProof.OnlineONSMatrix

namespace Tests.OnlineONSMatrixCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

theorem outer_semidefinite_empty
    {μ : ℝ} (hμ : 0 ≤ μ) (g : EuclideanSpace ℝ (Fin 0)) : (onsIncrement μ g).PosSemidef :=
  @ons_psd (Fin 0) _ _ μ hμ g

theorem outer_semidefinite_plane
    {μ : ℝ} (hμ : 0 ≤ μ) (g : EuclideanSpace ℝ (Fin 2)) : (onsIncrement μ g).PosSemidef :=
  @ons_psd (Fin 2) _ _ μ hμ g

theorem projected_size_empty
    {μ : ℝ} (hμ : 0 ≤ μ) (g z : EuclideanSpace ℝ (Fin 0)) :
    matrixNorm (onsIncrement μ g) z ^ 2 = μ * (inner ℝ g z)^2 :=
  @ons_square (Fin 0) _ _ μ hμ g z

theorem projected_size_plane
    {μ : ℝ} (hμ : 0 ≤ μ) (g z : EuclideanSpace ℝ (Fin 2)) :
    matrixNorm (onsIncrement μ g) z ^ 2 = μ * (inner ℝ g z)^2 :=
  @ons_square (Fin 2) _ _ μ hμ g z

theorem orthogonal_kernel_empty
    {μ : ℝ} (hμ : 0 < μ) (g z : EuclideanSpace ℝ (Fin 0)) :
    matrixNorm (onsIncrement μ g) z = 0 ↔ inner ℝ g z = 0 :=
  @ons_zero_direction (Fin 0) _ _ μ hμ g z

theorem orthogonal_kernel_plane
    {μ : ℝ} (hμ : 0 < μ) (g z : EuclideanSpace ℝ (Fin 2)) :
    matrixNorm (onsIncrement μ g) z = 0 ↔ inner ℝ g z = 0 :=
  @ons_zero_direction (Fin 2) _ _ μ hμ g z

theorem directional_model_empty
    {μ : ℝ} (hμ : 0 ≤ μ) (x g z : EuclideanSpace ℝ (Fin 0)) :
    matrixModel (onsIncrement μ g) x g z =
      inner ℝ g z + μ / 2 * (inner ℝ g (z-x))^2 :=
  @ons_model (Fin 0) _ _ μ hμ x g z

theorem directional_model_plane
    {μ : ℝ} (hμ : 0 ≤ μ) (x g z : EuclideanSpace ℝ (Fin 2)) :
    matrixModel (onsIncrement μ g) x g z =
      inner ℝ g z + μ / 2 * (inner ℝ g (z-x))^2 :=
  @ons_model (Fin 2) _ _ μ hμ x g z

end Tests.OnlineONSMatrixCanary
