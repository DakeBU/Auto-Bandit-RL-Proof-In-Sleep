import BanditRLProof.RL.PolicyScore
import BanditRLProof.OnlineBettingGain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112-115.
Theorem 9.4, first display. A smooth binary row has unit score magnitude at zero. Smoothness alone cannot ensure convergence of the undiscounted score series.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.StochasticGradientBandit BanditRL.OnlineBetting
noncomputable section
namespace BanditRLProof.PolicyGradient

def binaryPolicy (x : ℝ) (a : Bool) : ℝ :=
  softmaxProbability (fun b => x * signedOutcome b) a

def rowScore (a : Bool) : ℝ :=
  deriv (fun x => Real.log (binaryPolicy x a)) 0

theorem binary_score :
    (∀ x, (∀ a, 0 < binaryPolicy x a) ∧ (∑ a, binaryPolicy x a) = 1) ∧
    (∀ a, Differentiable ℝ (fun x => binaryPolicy x a)) ∧
    (∀ a, binaryPolicy 0 a = 1/2 ∧ rowScore a = signedOutcome a) := by
  have hp : ∀ a, binaryPolicy 0 a = 1/2 := by
    intro a
    norm_num [binaryPolicy, softmaxProbability, softmaxDenominator]
  refine ⟨fun x => ⟨softmaxProbability_pos _, softmaxProbability_sum _⟩, ?_, ?_⟩
  · intro a
    exact smooth_entry (fun (x : ℝ) b => x * signedOutcome b)
      (fun b => differentiable_id.mul_const _) a
  · intro a
    refine ⟨hp a, ?_⟩
    have h := (log_derivative (fun (u : ℝ) b => u * signedOutcome b)
      signedOutcome 0 (fun b => by simpa using (hasDerivAt_id' (0:ℝ)).mul_const (signedOutcome b)) a).deriv
    change rowScore a = signedOutcome a - ∑ b, binaryPolicy 0 b * signedOutcome b at h
    norm_num [Fintype.sum_bool, hp, signedOutcome] at h
    exact h

theorem full_score_fails (a : ℕ → Bool) :
    HasSum (fun t : ℕ => ((1:ℝ)/2)^t * 1) 2 ∧
    HasDerivAt (fun _ : ℝ => ∑' t : ℕ, ((1:ℝ)/2)^t * 1) 0 0 ∧
    (¬ Summable (fun t => rowScore (a t))) ∧
    (¬ Summable (fun t => (2:ℝ) * rowScore (a t))) := by
  have hs : HasSum (fun t : ℕ => ((1:ℝ)/2)^t * 1) 2 := by
    simpa using (show HasSum (fun t : ℕ => ((1:ℝ)/2)^t) 2 from by
      convert hasSum_geometric_of_lt_one (r := (1:ℝ)/2) (by norm_num) (by norm_num) using 1
      norm_num)
  have hnorm (t : ℕ) : ‖rowScore (a t)‖ = 1 := by
    rw [(binary_score.2.2 _).2]
    cases a t <;> norm_num [signedOutcome]
  refine ⟨hs, hasDerivAt_const _ _, ?_, ?_⟩
  · intro h
    have hz := h.tendsto_atTop_zero.norm
    simp only [hnorm, norm_zero] at hz
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hz)
  · intro h
    have hz := h.tendsto_atTop_zero.norm
    simp only [norm_mul, hnorm, mul_one, norm_zero] at hz
    have hh : ‖(2:ℝ)‖ = 0 := tendsto_nhds_unique tendsto_const_nhds hz
    norm_num at hh

end BanditRLProof.PolicyGradient
