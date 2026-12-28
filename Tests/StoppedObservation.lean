import BanditRLProof.RL.StoppedObservation
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.StoppedObservationCanary

open BanditRLProof.RL.FixedPrior

theorem upper_lock : stoppedAdd 1 1 (-1) = 1 := by
  exact barrier_fixed _ _ _ (by norm_num)

theorem lower_lock : stoppedAdd 1 (-1) 1 = -1 := by
  exact barrier_fixed _ _ _ (by norm_num)

theorem zero_cutoff : stoppedAdd 0 0 1 = 0 := by
  norm_num [stoppedAdd]

theorem near_edge : stoppedAdd 1 (99/100) 1 = 199/100 := by
  norm_num [stoppedAdd]

theorem overstep_negative : stoppedAdd 1 (-99/100) (-1) = -199/100 := by
  norm_num [stoppedAdd]

theorem orientation (b s z : ℝ) : stoppedAdd b (-s) (-z) = -stoppedAdd b s z := by
  unfold stoppedAdd
  rw [abs_neg]
  split <;> ring

theorem second_update : stoppedAdd 1 (stoppedAdd 1 (3/4) (1/2)) (-1) = 5/4 := by
  norm_num [stoppedAdd]

theorem negative_cost : Real.exp (1/2) ≤ 7/4 := by
  have h := barrier_exponential 1 0 (-1) (1/2) (by norm_num) (by norm_num) (by norm_num)
  norm_num [stoppedAdd,Real.exp_zero] at h ⊢
  exact h

end Tests.StoppedObservationCanary
