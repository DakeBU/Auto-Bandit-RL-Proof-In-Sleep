import BanditRLProof.OnlineRankUpdate

namespace Tests.OnlineRankUpdateCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder

theorem base_factor_empty
    (u v : (Fin 0) → ℝ) : ((1 : Matrix (Fin 0) (Fin 0) ℝ) + vecMulVec u v).det = 1 + v ⬝ᵥ u :=
  @outer_identity_det (Fin 0) _ _ u v

theorem base_factor_plane
    (u v : (Fin 2) → ℝ) : ((1 : Matrix (Fin 2) (Fin 2) ℝ) + vecMulVec u v).det = 1 + v ⬝ᵥ u :=
  @outer_identity_det (Fin 2) _ _ u v

theorem general_update_empty
    (B : Matrix (Fin 0) (Fin 0) ℝ) (hB : IsUnit B.det) (u v : (Fin 0) → ℝ) :
    (B + vecMulVec u v).det = B.det * (1 + v ⬝ᵥ B⁻¹.mulVec u) :=
  @det_add_outer (Fin 0) _ _ B hB u v

theorem general_update_plane
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : IsUnit B.det) (u v : (Fin 2) → ℝ) :
    (B + vecMulVec u v).det = B.det * (1 + v ⬝ᵥ B⁻¹.mulVec u) :=
  @det_add_outer (Fin 2) _ _ B hB u v

theorem subtract_vector_empty
    (B : Matrix (Fin 0) (Fin 0) ℝ) (hB : IsUnit B.det) (μ : ℝ) (u : (Fin 0) → ℝ) :
    (B - μ • rankOneGram u).det = B.det * (1 - μ * (u ⬝ᵥ B⁻¹.mulVec u)) :=
  @det_remove_gram (Fin 0) _ _ B hB μ u

theorem subtract_vector_plane
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : IsUnit B.det) (μ : ℝ) (u : (Fin 2) → ℝ) :
    (B - μ • rankOneGram u).det = B.det * (1 - μ * (u ⬝ᵥ B⁻¹.mulVec u)) :=
  @det_remove_gram (Fin 2) _ _ B hB μ u

theorem positive_prefix_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 ≤ μ) (g : ℕ → (Fin 0) → ℝ) (t : ℕ) :
    (slopeMatrix ρ μ g t).PosDef :=
  @slope_matrix_positive (Fin 0) _ _ ρ μ hρ hμ g t

theorem positive_prefix_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 ≤ μ) (g : ℕ → (Fin 2) → ℝ) (t : ℕ) :
    (slopeMatrix ρ μ g t).PosDef :=
  @slope_matrix_positive (Fin 2) _ _ ρ μ hρ hμ g t

end Tests.OnlineRankUpdateCanary
