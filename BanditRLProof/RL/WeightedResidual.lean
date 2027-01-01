import BanditRLProof.RL.FactorEnergy

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Apply weighted Cauchy–Schwarz to one
pair of factors and then insert both squared bounds.
-/

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem weighted_residual :
  ∀ {d : ℕ} (l U D : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) (t : ℕ), 0 < l →
    let z := fun i => (x i).ofLp
    let V := regularizedPrefixFeatureGram l z t
    (matrixNorm V w)^2 ≤ U → (widthAt l z t)^2 ≤ D →
    |⟪x t,w⟫| ≤ matrixNorm V w * widthAt l z t ∧
    |⟪x t,w⟫| ≤ Real.sqrt U * Real.sqrt D := by
  intro d l U D x w t hl z V hu hd
  have hp : V.PosDef := regularizedPrefixFeatureGram_posDef l hl _ _
  have h : |⟪x t,w⟫| ≤ matrixNorm V w * widthAt l z t := by
    rw [show ⟪x t,w⟫ = w.ofLp ⬝ᵥ star (x t).ofLp from
      EuclideanSpace.inner_eq_star_dotProduct (x t) w,star_trivial]
    exact abs_dotProduct_le_matrixNorm_mul_confidenceWidth V hp w (z t)
  exact ⟨h,h.trans (mul_le_mul (Real.le_sqrt_of_sq_le hu) (Real.le_sqrt_of_sq_le hd)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))⟩

end BanditRLProof.RL.BellmanRank
