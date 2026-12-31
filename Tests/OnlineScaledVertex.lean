import BanditRLProof.OnlineScaledVertex
import Tests.OnlineScaledPrior

namespace Tests.OnlineScaledVertexCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy
open Tests.OnlineScaledPriorCanary

local notation "Price" => (![1,3] : Fin 2 → ℝ)
local notation "Fees" => (![1,-3] : Fin 2 → ℝ)

theorem divergence_exact :
    divergence (weightedEntropy Price) (massSimplexVertex 1 1) (scaleSeed Price 0) =
      3 * Real.log 4 - 3/2 := by
  have hx := (scale_seed_valid 0 pair_positive first_min).2.1
  rw [scale_vertex_formula Price _ _ (fun i => (hx i).1.trans_le (hx i).2)]
  rw [Fin.sum_univ_two,proportional,seed_residual_mass]
  norm_num
  ring

theorem divergence_cap :
    divergence (weightedEntropy Price) (massSimplexVertex 1 0) (scaleSeed Price 0) ≤
      1 + Real.log 4 := by
  simpa [Fin.sum_univ_two,show (1 : ℝ) + 3 = 4 by norm_num] using scale_seed_divergence 0 pair_positive first_min 0

theorem within_price : ∀ i, |Fees i| ≤ Price i := by
  intro i
  fin_cases i <;> norm_num

theorem negative_cap :
    (∑ i, massSimplexVertex 1 1 i * Fees i ^ 2 / Price i) ≤ 3 :=
  scale_vertex_square 1 pair_positive within_price

theorem negative_tight :
    (∑ i, massSimplexVertex 1 1 i * Fees i ^ 2 / Price i) = 3 := by
  norm_num [Fin.sum_univ_two,massSimplexVertex,Pi.single_apply]

end Tests.OnlineScaledVertexCanary
