import BanditRLProof.RL.NonconcaveSoftmax
import Tests.SoftmaxKernel
import Tests.TwoMoveValue
import Tests.TwoMoveLogits
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.NonconcaveSoftmaxCanary

open BanditRLProof.PolicyGradient Tests.SoftmaxKernelCanary Tests.TwoMoveValueCanary Tests.TwoMoveLogitsCanary

theorem half_discount_gap :
    1/2 * ((1/2) * twoMoveMean 1 (pairedLogits (Real.log 3))) +
      1/2 * ((1/2) * twoMoveMean 1 (pairedLogits (-Real.log 3))) -
      (1/2) * twoMoveMean 1 (pairedLogits 0) = 1/32 := by
  rw [fork_gap 1 (1/2)]
  norm_num

theorem unweighted_counterexample :
    ¬ ConcaveOn ℝ Set.univ (twoMoveMean 1) := by
  simpa using positive_fork_gap 1 1 (by norm_num) (by norm_num)

theorem half_discount_start :
    letI := softmax_table_markov (pairedLogits (Real.log 3))
    stateValue forkDynamics (softmaxTable (pairedLogits (Real.log 3))) (forkPay 1) (1/2) 0 =
      9/32 := by
  letI := softmax_table_markov (pairedLogits (Real.log 3))
  unfold forkDynamics
  rw [fork_discounted _ _ (by norm_num) (by norm_num) (by norm_num),unit_payments.1]
  norm_num

theorem actual_midpoint :
    letI := softmax_table_markov (pairedLogits 0)
    stateValue forkDynamics (softmaxTable (pairedLogits 0)) (forkPay (1/2)) (3/4) 0 =
      3/32 := by
  letI := softmax_table_markov (pairedLogits 0)
  unfold forkDynamics
  rw [fork_discounted _ _ (by norm_num) (by norm_num) (by norm_num),(fork_endpoints _).2.2]
  norm_num

theorem effect_of_discount :
    letI := softmax_table_markov (pairedLogits (Real.log 3))
    stateValue forkDynamics (softmaxTable (pairedLogits (Real.log 3))) (forkPay 1) (1/2) 0 ≠
      twoMoveMean 1 (pairedLogits (Real.log 3)) := by
  letI := softmax_table_markov (pairedLogits (Real.log 3))
  have h := half_discount_start
  rw [h,unit_payments.1]
  norm_num

theorem discounted_counterexample :
    ∃ h : ∀ θ : Fin 5 → Bool → ℝ, IsMarkovKernel (softmaxTable θ),
      ¬ ConcaveOn ℝ Set.univ (fun θ =>
        letI := h θ
        stateValue forkDynamics (softmaxTable θ) (forkPay 1) (1/2) 0) :=
  proposition_9_7 1 (1/2) (by norm_num) (by norm_num)

end Tests.NonconcaveSoftmaxCanary
