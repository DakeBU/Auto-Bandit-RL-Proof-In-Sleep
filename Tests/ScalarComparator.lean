import BanditRLProof.RL.ScalarComparator
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarComparatorCanary

open BanditRLProof.RL.FixedPrior

theorem choose_zero : bestEnd (-2) 5 0 = 5 := by
  norm_num [bestEnd]

theorem choose_negative : bestEnd (-2) 5 (-1/5) = -2 := by
  norm_num [bestEnd]

theorem positive_interval : bestEnd 2 3 (1/3) = 3 := by
  norm_num [bestEnd]

theorem bounded_best (m : ℝ) :
    bestEnd (-2) 5 m ∈ Set.Icc (-2:ℝ) 5 ∧
      ∀ z ∈ Set.Icc (-2:ℝ) 5, m*z ≤ m*bestEnd (-2) 5 m :=
  best_end_optimal _ _ _ _ (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
    (fun _ hz => hz)

theorem endpoint_on_input (l h : ℝ) :
    Measurable (fun p : ℝ × ℝ => bestEnd l h p.2) :=
  (best_end_measurable l h).comp measurable_snd

end Tests.ScalarComparatorCanary
