import BanditRLProof.OnlineIndexBudget
import Tests.OnlineWeightedSupport
import Tests.OnlineWeightedPath
import Tests.OnlineIndexWeight
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineIndexBudgetCanary

open BanditRL.OnlineTraining Tests.OnlineWeightedSupportCanary Tests.OnlineWeightedPathCanary Tests.OnlineIndexWeightCanary

theorem first_linear :
    (indexWeight 0 * 2)^2 / (∑ i ∈ range (0+1), indexWeight i * 2) / 2 = 1 := by
  rw [index_charge 2 2 (by norm_num)]
  norm_num

theorem second_linear :
    (indexWeight 1 * 2)^2 / (∑ i ∈ range (1+1), indexWeight i * 2) / 2 = 4/3 := by
  rw [index_charge 2 2 (by norm_num)]
  norm_num

theorem short_bound :
    ((∑ t ∈ range 2, (indexWeight t * 2)^2 / (∑ i ∈ range (t+1), indexWeight i * 2)) / 2) /
      (∑ t ∈ range 2, indexWeight t) ≤ 4/3 := by
  have h := index_budget 2 2 (by norm_num) 2 (by decide)
  norm_num at h ⊢
  exact h

theorem zero_cost (T : ℕ) :
    ((∑ t ∈ range T, (indexWeight t * 0)^2 / (∑ i ∈ range (t+1), indexWeight i * 2)) / 2) /
      (∑ t ∈ range T, indexWeight t) ≤ 0 := by
  simp

end Tests.OnlineIndexBudgetCanary
