import BanditRLProof.OnlineShorterGame
import Mathlib.Tactic

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineShorterGameCanary

open BanditRL.OnlineLower

theorem changing_decision :
    linearCost (fun _ h => ∑ i, h i) (fun i => if i < 1 then (2:ℝ) else 0) (-3) 3 = 6 := by
  rw [cost_zero_extension (fun _ h => ∑ i, h i) (fun _ => 2) (-3) 1 3 (by decide)]
  norm_num [real_regret_sum, linearRun]

theorem empty_prefix (P : LinearPolicy (E := ℝ)) (g : ℕ → ℝ) (u : ℝ) :
    linearCost P (fun i => if i < 0 then g i else 0) u 9 = 0 := by
  rw [cost_zero_extension P g u 0 9 (by decide),real_regret_sum]
  exact sum_range_zero _

theorem weaker_budget :
    scalarCeilings 5 2 1 1 ⊆ scalarCeilings 4 2 1 3 :=
  restrict_ceiling 4 5 (by decide) 2 1 1 3 (by norm_num) (by norm_num)

theorem zero_radius (n : ℕ) : (-1:ℝ) ∉ scalarCeilings n 0 0 0 := by
  intro h
  have := scalar_ceiling_nonneg n 0 0 0 le_rfl le_rfl (-1) h
  norm_num at this

theorem odd_comparison :
    scalarValue 4 2 1 3 ≤ scalarValue 5 2 1 1 ∧ scalarValue 5 2 1 1 ≤ tunedRate 5 2 1 1 :=
  shorter_value_bounds 4 5 (by decide) (by decide) 2 1 1 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem zero_gradient_only :
    scalarCeilings 8 1 0 0 ⊆ scalarCeilings 0 1 0 0 :=
  restrict_ceiling 0 8 (by decide) 1 0 0 0 le_rfl le_rfl

end Tests.OnlineShorterGameCanary
