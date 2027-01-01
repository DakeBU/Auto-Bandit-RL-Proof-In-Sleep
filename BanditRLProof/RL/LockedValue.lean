import BanditRLProof.RL.TableDerivative
import BanditRLProof.RL.InitialOccupation
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–127.
A two-state discounted process stays in its initial state. Calculate its stationary values and the actual softmax return for each point mass.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def lockedPay (x : Bool × Bool) : ℝ := if x.1 = true ∧ x.2 = true then 1 else 0

theorem locked_pay_range (x : Bool × Bool) :
    lockedPay x ∈ Set.Icc (0:ℝ) 1 := by
  unfold lockedPay
  split <;> simp

theorem locked_state_value (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) (π : Kernel Bool Bool) [IsMarkovKernel π] (s : Bool) :
    stateValue P π lockedPay (1/2) s = if s then 2 * (π s).real {true} else 0 := by
  obtain ⟨hv,hq⟩ := stationary_consistency P π locked_pay_range
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  have hmass : (π s).real {true} + (π s).real {false} = 1 := by
    have h := integral_fintype (μ := π s) (f := fun _ : Bool => (1:ℝ)) Integrable.of_finite
    rw [integral_const,probReal_univ,Fintype.sum_bool] at h
    simpa using h.symm
  specialize hv s
  rw [integral_fintype Integrable.of_finite,Fintype.sum_bool] at hv
  simp only [smul_eq_mul,hq,hP,integral_dirac] at hv
  rw [show (π s).real {false} = 1 - (π s).real {true} by linarith] at hv
  cases s <;> norm_num [lockedPay] at hv ⊢ <;> linarith

theorem locked_return (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) (θ : Bool → Bool → ℝ) (s : Bool) :
    logitReturn P (Measure.dirac s) (1/2) lockedPay θ =
      if s then 2 * softmaxProbability (θ s) true else 0 := by
  letI := softmax_table_markov θ
  unfold logitReturn
  rw [initial_objective P _ _ _ (by norm_num) (by norm_num) _ locked_pay_range]
  rw [primalCost,Finset.sum_eq_single s]
  · rw [measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton s),ENNReal.toReal_one,
      one_mul,locked_state_value P hP,softmax_table_mass]
  · intro t _ h
    rw [measureReal_def,Measure.dirac_apply' _ (measurableSet_singleton t)]
    simp [Set.indicator_of_notMem (show s ∉ ({t} : Set Bool) by simpa using h.symm)]
  · simp

end BanditRLProof.PolicyGradient
