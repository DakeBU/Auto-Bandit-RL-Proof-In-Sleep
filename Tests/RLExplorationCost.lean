import BanditRLProof.RL.RLExplorationCost
open Finset
open MeasureTheory ProbabilityTheory BanditRLProof BanditRLProof.UCB
noncomputable section
open BanditRLProof.RL.Exploration
namespace Tests.RLExplorationCostCanary

theorem short_horizon (x : ActionTrace (Fin 2)) (h : ∀ a, pullCount x a 2 = 1) :
    realMeanRegret ![(0:ℝ), 1] x 2 = 1 := by
  have hh := exact_cost (m := 1) (T := 2) ![(0:ℝ), 1] 1 x
    (by intro a; fin_cases a <;> norm_num) le_rfl h (by intro t ht hlt; omega)
  simpa [Fin.sum_univ_two, two_gaps.1, two_gaps.2] using hh

theorem equal_arms (b : Fin 2) : realMeanGap (fun _ => (1:ℝ)) b = 0 :=
  optimal_gap _ b (fun _ => le_rfl)

theorem unit_gap_rounding {z : ℝ} (hz : 0 ≤ z) : (⌈z⌉₊ : ℝ) < z+1 := by
  have hg : 0 < ∑ a, realMeanGap ![(0:ℝ), 1] a := by
    simp [Fin.sum_univ_two, two_gaps.1, two_gaps.2]
  simpa [Fin.sum_univ_two, two_gaps.1, two_gaps.2] using (rounded_cost _ _ hz hg).2

end Tests.RLExplorationCostCanary
