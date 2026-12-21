import BanditRLProof.OnlineLocalSplit
open Set Finset BanditRL.OnlineBregman
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.SplitCanary

theorem midpoint_missing : (0:ℝ) ∈ segment ℝ (1:ℝ) (-1) ∧
    (0:ℝ) ∉ ({-1,1} : Set ℝ) := by
  refine ⟨⟨1/2,1/2,by norm_num,by norm_num,by norm_num,?_⟩,by norm_num⟩
  norm_num [smul_eq_mul]

theorem both_costs (z w : ℝ) :
    splitPenalty (-1) - splitPenalty 1 +
      min (localCost splitPenalty 1 z) (localCost splitPenalty 1 w) = 3/2 := by
  rw [split_cost,split_cost]
  norm_num [splitPenalty]

theorem interior_better : splitPenalty (1/2) < splitPenalty 1 ∧
    splitPenalty (1/2) < splitPenalty (-1) := by
  norm_num [splitPenalty]

theorem wrong_direction :
    ¬ (∀ y ∈ ({-1,1} : Set ℝ), 0 ≤ inner ℝ (gradient splitPenalty 1) (y-1)) := by
  intro h
  have hn := h (-1) (by simp)
  rw [(split_grad 1).gradient] at hn
  norm_num [show ∀ x y : ℝ, inner ℝ x y = y*x from fun _ _ => rfl] at hn

end Tests.SplitCanary
