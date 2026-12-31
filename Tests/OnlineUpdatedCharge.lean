import BanditRLProof.OnlineUpdatedCharge
import Tests.OnlineRankUpdate

namespace Tests.OnlineUpdatedChargeCanary

open Set Finset Matrix BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open scoped InnerProductSpace MatrixOrder
open Tests.OnlineRankUpdateCanary

theorem reverse_determinant_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (t : ℕ) :
    (slopeMatrix ρ μ g t).det = (slopeMatrix ρ μ g (t+1)).det *
      (1 - μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t))) :=
  @slope_det_step (Fin 0) _ _ ρ μ hρ hμ g t

theorem reverse_determinant_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (t : ℕ) :
    (slopeMatrix ρ μ g t).det = (slopeMatrix ρ μ g (t+1)).det *
      (1 - μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t))) :=
  @slope_det_step (Fin 2) _ _ ρ μ hρ hμ g t

theorem updated_difference_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (t : ℕ) :
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) =
      1 - (slopeMatrix ρ μ g t).det / (slopeMatrix ρ μ g (t+1)).det :=
  @updated_charge_identity (Fin 0) _ _ ρ μ hρ hμ g t

theorem updated_difference_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (t : ℕ) :
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) =
      1 - (slopeMatrix ρ μ g t).det / (slopeMatrix ρ μ g (t+1)).det :=
  @updated_charge_identity (Fin 2) _ _ ρ μ hρ hμ g t

theorem charge_range_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (t : ℕ) :
    0 ≤ μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) ∧
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) < 1 :=
  @updated_charge_range (Fin 0) _ _ ρ μ hρ hμ g t

theorem charge_range_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (t : ℕ) :
    0 ≤ μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) ∧
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) < 1 :=
  @updated_charge_range (Fin 2) _ _ ρ μ hρ hμ g t

theorem step_log_empty
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 0) → ℝ) (t : ℕ) :
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) ≤
      Real.log (slopeMatrix ρ μ g (t+1)).det - Real.log (slopeMatrix ρ μ g t).det :=
  @updated_charge_log (Fin 0) _ _ ρ μ hρ hμ g t

theorem step_log_plane
    {ρ μ : ℝ} (hρ : 0 < ρ) (hμ : 0 < μ) (g : ℕ → (Fin 2) → ℝ) (t : ℕ) :
    μ * (g t ⬝ᵥ (slopeMatrix ρ μ g (t+1))⁻¹.mulVec (g t)) ≤
      Real.log (slopeMatrix ρ μ g (t+1)).det - Real.log (slopeMatrix ρ μ g t).det :=
  @updated_charge_log (Fin 2) _ _ ρ μ hρ hμ g t

end Tests.OnlineUpdatedChargeCanary
