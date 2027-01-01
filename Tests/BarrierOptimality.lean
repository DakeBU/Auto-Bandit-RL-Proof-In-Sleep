import BanditRLProof.RL.BarrierOptimality
import Tests.BarrierStationarity
import Tests.BarrierCoverage
import Tests.StateMismatch
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierOptimalityCanary

open BanditRLProof.PolicyGradient Tests.BarrierStationarityCanary Tests.BarrierCoverageCanary Tests.StateMismatchCanary

theorem training_full (u : Unit) : 0 < law.real {u} := by
  cases u
  rw [law,measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton ()),ENNReal.toReal_one]
  exact zero_lt_one

theorem covered_comparison (σ : Kernel Unit Bool) [IsMarkovKernel σ] :
    letI := softmax_table_markov init
    primalCost law (stateValue loopZero σ noPay (1/2)) ≤
      primalCost law (stateValue loopZero (softmaxTable init) noPay (1/2)) := by
  letI := softmax_table_markov init
  have h := barrier_comparison loopZero law (1/2) (by norm_num) (by norm_num)
    noPay zero_reward_bounds 0 0 init (stationary 0) (by norm_num) law σ
    (fun u e => False.elim ((training_full u).ne' e))
  simpa only [mul_zero, zero_div, zero_mul, sub_nonpos] using h

theorem current_optimal :
    letI := softmax_table_markov init
    primalCost law (topV loopZero noPay (1/2)) ≤
      primalCost law (stateValue loopZero (softmaxTable init) noPay (1/2)) := by
  letI := softmax_table_markov init
  obtain ⟨σ,hσ,_,hb⟩ := barrier_full_support loopZero law (1/2) (by norm_num) (by norm_num)
    noPay zero_reward_bounds 0 0 init (stationary 0) (by norm_num) training_full
  simpa only [mul_zero,zero_div,zero_mul,sub_zero] using hb law

theorem positive_weight (σ : Kernel Unit Bool) [IsMarkovKernel σ]
    (ho : stateValue loopZero σ noPay (1/2) = topV loopZero noPay (1/2)) :
    letI := softmax_table_markov init
    primalCost law (topV loopZero noPay (1/2)) -
        4 * stateMismatch (fun u => law.real {u}) (visits (planMass loopZero (1/2) law σ)) ≤
      primalCost law (stateValue loopZero (softmaxTable init) noPay (1/2)) := by
  letI := softmax_table_markov init
  have h := theorem_10_4 loopZero law (1/2) (by norm_num) (by norm_num)
    noPay zero_reward_bounds 1 0 init (stationary 1) (by norm_num) law σ ho
    (fun u e => False.elim ((training_full u).ne' e))
  norm_num at h ⊢
  exact h

end Tests.BarrierOptimalityCanary
