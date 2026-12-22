import BanditRLProof.RL.WeightedResidual

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.WeightedResidualCanary

theorem zero_width (x : ℕ → EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 1))
    (h : widthAt 1 (fun i => (x i).ofLp) 0 = 0) : ⟪x 0,w⟫ = 0 := by
  have hs := (weighted_residual 1 _ _ x w 0 zero_lt_one le_rfl le_rfl).1
  simpa [h] using hs

theorem unit_budgets (x : ℕ → EuclideanSpace ℝ (Fin 1))
    (w : EuclideanSpace ℝ (Fin 1))
    (hu : (matrixNorm (regularizedPrefixFeatureGram 1 (fun i => (x i).ofLp) 1) w)^2 ≤ 1)
    (hd : (widthAt 1 (fun i => (x i).ofLp) 1)^2 ≤ 1) : |⟪x 1,w⟫| ≤ 1 := by
  simpa using (weighted_residual 1 1 1 x w 1 zero_lt_one hu hd).2

end Tests.WeightedResidualCanary
