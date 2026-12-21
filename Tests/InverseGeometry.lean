import BanditRLProof.RL.InverseGeometry

open Set Matrix BanditRLProof.OFUL
open scoped Matrix.Norms.Frobenius
open BanditRLProof.RL.Covering

namespace Tests.InverseGeometryCanary

theorem zero_dimension {l : ℝ} (hl : 0 < l) (V : Matrix (Fin 0) (Fin 0) ℝ)
    (h : (V - Matrix.scalar (Fin 0) l).PosSemidef) : ‖V⁻¹‖ = 0 :=
  le_antisymm (by simpa using (inverse_geometry hl V h).2.1) (norm_nonneg _)

theorem exact_floor {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ 1) :
    dotProduct x (((Matrix.scalar (Fin d) 4)⁻¹).mulVec x) ≤ (1:ℝ)/4 := by
  have h : (Matrix.scalar (Fin d) (4:ℝ) - Matrix.scalar (Fin d) 4).PosSemidef := by
    rw [sub_self]
    exact Matrix.PosSemidef.zero
  exact ((inverse_geometry (by norm_num) _ h).2.2 x hx).2

end Tests.InverseGeometryCanary
