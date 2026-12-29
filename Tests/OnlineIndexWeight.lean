import BanditRLProof.OnlineIndexWeight
import Tests.OnlineWeightedSupport
import Tests.OnlineWeightedPath
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineIndexWeightCanary

open BanditRL.OnlineTraining Tests.OnlineWeightedSupportCanary Tests.OnlineWeightedPathCanary

theorem first_weight : indexWeight 0 = 1 := by norm_num [indexWeight]

theorem positive_index (t : ℕ) : indexWeight t ≠ 0 := (index_positive t).ne'

theorem mass_three : (∑ t ∈ range 3, indexWeight t) = 6 := by
  rw [index_mass]
  norm_num

theorem step_second : curvedStep (fun i => indexWeight i * 2) 1 = 1/6 := by
  rw [index_step]
  norm_num

theorem times_feedback :
    curvedStep (fun i => indexWeight i * 2) 1 * indexWeight 1 = 1/3 := by
  rw [step_second]
  norm_num [indexWeight]

theorem zero_scale : curvedStep (fun i => indexWeight i * 0) 2 = 0 := by
  rw [index_step]
  norm_num

theorem first_uniform :
    ((∑ t ∈ range 1, (1 * (2:ℝ))^2 / (∑ _i ∈ range (t+1), 1 * (2:ℝ))) / 2) /
      (∑ _t ∈ range 1, (1:ℝ)) ≤ 1 := by
  have h := uniform_budget 2 2 (by norm_num) 1 (by decide)
  norm_num at h ⊢

end Tests.OnlineIndexWeightCanary
