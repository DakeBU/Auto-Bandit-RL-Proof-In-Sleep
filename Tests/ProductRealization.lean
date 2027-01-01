import BanditRLProof.RL.ProductRealization

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ProductRealizationCanary

theorem empty_product (M : Model Unit Bool)
    (φ : Unit × Bool → EuclideanSpace ℝ (Fin 2))
    (T : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (hb : boundedBackups M 0 φ 1 T) :
    ∃ g, realizes M 0 (productScore 0 φ 1 g) ∧ productWeight 0 φ 1 g 0 = 0 := by
  obtain ⟨⟨g,hg⟩,ht,_⟩ := product_realization M 0 φ 1 T zero_le_one hb
  exact ⟨g,hg,ht g⟩

theorem past_end (φ : Unit × ℕ → EuclideanSpace ℝ (Fin 2))
    (g : Fin 2 → ↥(weights (fun s a => φ (s,a)) 3 2)) (y : Unit × ℕ) :
    productScore 2 φ 3 g 4 y = 0 := by
  simp [productScore,productWeight,table]

end Tests.ProductRealizationCanary
