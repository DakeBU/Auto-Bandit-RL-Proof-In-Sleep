import BanditRLProof.OnlineScaledComparison
import Tests.OnlineScaledFee

namespace Tests.OnlineScaledComparisonCanary

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman BanditRL.OnlineEntropy
open Tests.OnlineScaledFeeCanary

local notation "TwoScale" => (![1,49/24] : Fin 2 → ℝ)
local notation "CenterMass" => (![1/2,1/2] : Fin 2 → ℝ)
local notation "CheapEdge" => (![1,0] : Fin 2 → ℝ)
local notation "Equalized" => (![-1,-7/8] : Fin 2 → ℝ)

theorem two_scale_pos : ∀ i, 0 < TwoScale i := by
  intro i
  fin_cases i <;> norm_num

theorem center_pos : ∀ i, 0 < CenterMass i := by
  intro i
  fin_cases i <;> norm_num

theorem center_valid : CenterMass ∈ nonnegativeMassSimplex 2 1 :=
  ⟨fun i => (center_pos i).le,by norm_num [Fin.sum_univ_two]⟩

theorem edge_valid : CheapEdge ∈ nonnegativeMassSimplex 2 1 := by
  constructor
  · intro i
    fin_cases i <;> norm_num
  · norm_num [Fin.sum_univ_two]

theorem edge_formula :
    divergence (weightedEntropy TwoScale) CheapEdge CenterMass = Real.log 2 + 25/48 := by
  rw [(scale_formula _ _ _ edge_valid.1 center_pos).2]
  norm_num [Fin.sum_univ_two]
  ring

theorem strict_at_edge : 0 < divergence (weightedEntropy TwoScale) CheapEdge CenterMass := by
  obtain ⟨hn,he⟩ := scale_strict two_scale_pos edge_valid.1 center_pos
  refine lt_of_le_of_ne hn (Ne.symm (mt he.mp ?_))
  intro h
  have h₀ := congrFun h 0
  norm_num at h₀

theorem common_shift :
    ∀ i, TwoScale i * Real.log (CenterMass i / CenterMass i) +
      1/5 * scaledFee (1/5) (TwoScale i) (Equalized i) = -4/25 := by
  intro i
  fin_cases i <;> norm_num [scaledFee]

theorem edge_objective_identity :
    divergence (weightedEntropy TwoScale) CheapEdge CenterMass +
      1/5 * (∑ i, scaledFee (1/5) (TwoScale i) (Equalized i) * CheapEdge i) =
    divergence (weightedEntropy TwoScale) CenterMass CenterMass +
      1/5 * (∑ i, scaledFee (1/5) (TwoScale i) (Equalized i) * CenterMass i) +
        divergence (weightedEntropy TwoScale) CheapEdge CenterMass :=
  scale_compare center_pos center_pos center_valid common_shift _ edge_valid

end Tests.OnlineScaledComparisonCanary
