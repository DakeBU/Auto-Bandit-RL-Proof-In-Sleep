import BanditRLProof.RL.LockedValue

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–127.
At the uniform table the unvisited state has two different advantages despite having zero visitation from the training state.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def lockedAdv (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P] (s a : Bool) : ℝ :=
  letI := softmax_table_markov (0 : Bool → Bool → ℝ)
  advantage P lockedPay (1/2) (softmaxTable (0 : Bool → Bool → ℝ)) (s,a)

theorem locked_advantage (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) (a : Bool) :
    lockedAdv P true a = if a then 1/2 else -(1/2) := by
  letI := softmax_table_markov (0 : Bool → Bool → ℝ)
  have hq := (stationary_consistency P (softmaxTable (0 : Bool → Bool → ℝ)) locked_pay_range
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).2 (true,a)
  unfold lockedAdv advantage
  rw [hq,hP,integral_dirac,locked_state_value P hP,softmax_table_mass]
  cases a <;> norm_num [lockedPay,softmaxProbability,softmaxDenominator]

theorem locked_missing_state (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) :
    letI := softmax_table_markov (0 : Bool → Bool → ℝ)
    visits (planMass P (1/2) (Measure.dirac false) (softmaxTable (0 : Bool → Bool → ℝ))) true = 0 := by
  let θ : Bool → Bool → ℝ := 0
  letI := softmax_table_markov θ
  have h := lemma_10_2 P (Measure.dirac false) (1/2) (by norm_num) (by norm_num)
    lockedPay locked_pay_range θ true true
  have hv : advantage P lockedPay (1/2) (softmaxTable θ) (true,true) = 1/2 := by
    exact (locked_advantage P hP true).trans rfl
  have hzero : (fun t : ℝ => logitReturn P (Measure.dirac false) (1/2) lockedPay
      (θ + t • logitUnit true true)) = fun _ => 0 :=
    funext fun t => (locked_return P hP _ false).trans rfl
  rw [hzero,hv] at h
  have e := h.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hp := softmaxProbability_pos (θ true) true
  change visits (planMass P (1/2) (Measure.dirac false) (softmaxTable θ)) true = 0
  norm_num at e
  exact e.resolve_right hp.ne'

end BanditRLProof.PolicyGradient
