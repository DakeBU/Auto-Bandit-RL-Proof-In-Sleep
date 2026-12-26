import BanditRLProof.OnlineTrainingWeights
import Mathlib.Tactic

open Finset

noncomputable section
namespace Tests.OnlineTrainingWeightsCanary

open BanditRL.OnlineTraining

theorem empty_mass :
    2 * Real.sqrt ((0:ℝ) + 1) - 2 ≤
      ∑ t ∈ range 0, 1 / Real.sqrt ((t : ℝ) + 1) := by
  norm_num

theorem first_lower : 2 * Real.sqrt 2 - 2 ≤ 1 := by
  have h := root_mass 1
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem one_budget :
    (∑ t ∈ range 1, (1 / (5 * Real.sqrt ((t : ℝ) + 1)) * 5) ^ 2) = 1 := by
  rw [(reciprocal_energy 1 (by decide) 5 (by norm_num)).1]
  norm_num [Finset.sum_range_succ]

theorem two_budget :
    (∑ t ∈ range 2, (1 / (3 * Real.sqrt ((t : ℝ) + 1)) * 3) ^ 2) = 3 / 2 := by
  rw [(reciprocal_energy 2 (by decide) 3 (by norm_num)).1]
  norm_num [Finset.sum_range_succ]

end Tests.OnlineTrainingWeightsCanary
