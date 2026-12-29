import BanditRLProof.OnlineAllHorizons
import Tests.OnlineShorterGame
import Tests.OnlineEvenScale
import Mathlib.Tactic

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineAllHorizonsCanary

open BanditRL.OnlineLower Tests.OnlineShorterGameCanary Tests.OnlineEvenScaleCanary

theorem upper_budget_floor :
    Tendsto (fun n : ℕ => scalarValue (2*(n/2)) 2 3 3 /
      (2*3*Real.sqrt ((n : ℝ)*Real.log n))) atTop (𝓝 1) :=
  shorter_even_value_limit 2 3 3 (by norm_num) (by norm_num) (by norm_num)

theorem alternating_bounds (n : ℕ) :
    (1:ℝ) ≤ (if Even n then 1 else 3) ∧ (if Even n then (1:ℝ) else 3) ≤ 3 := by
  split_ifs <;> norm_num

theorem alternating_first :
    Tendsto (fun n : ℕ => scalarValue n 2 3 (if Even n then 1 else 3) /
      (2*3*Real.sqrt ((n : ℝ)*Real.log n))) atTop (𝓝 1) :=
  scalar_value_all 2 3 (by norm_num) (by norm_num)
    (fun n => if Even n then 1 else 3) 1 3 (by norm_num) alternating_bounds

theorem alternating_second :
    Tendsto (fun n : ℕ => scalarValue n 2 3 (if Even n then 1 else 3) /
      comparisonScale n 2 3 (if Even n then 1 else 3)) atTop (𝓝 (Real.sqrt 2)) :=
  scalar_value_all_rescaled 2 3 (by norm_num) (by norm_num)
    (fun n => if Even n then 1 else 3) 1 3 (by norm_num) alternating_bounds

end Tests.OnlineAllHorizonsCanary
