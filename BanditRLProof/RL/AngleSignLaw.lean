import BanditRLProof.RL.AngleSeedRate
import BanditRLProof.RL.OfflineLower
import BanditRLProof.ConcentrationSubGaussian
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Recover the binary distribution and its prescribed mean.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def signExperiment (u : ℝ) : Measure Bool :=
  BanditRLProof.Exp3.finiteActionMeasure univ (BanditRLProof.FixedRegression.signMass u)

theorem sign_law_distribution (u : ℝ) (hu : |u| ≤ 1/2) :
    BanditRLProof.Exp3.FiniteActionDistribution univ (BanditRLProof.FixedRegression.signMass u) := by
  refine ⟨fun b _ => (sign_chance_pos u hu b).le, ?_⟩
  rw [Fintype.sum_bool]
  exact (sign_chance_law u).1

theorem sign_law_probability (u : ℝ) (hu : |u| ≤ 1/2) :
    IsProbabilityMeasure (signExperiment u) := by
  exact BanditRLProof.Exp3.finiteActionMeasure_isProbabilityMeasure _ _ (sign_law_distribution u hu)

theorem sign_law_atom (u : ℝ) (hu : |u| ≤ 1/2) (b : Bool) :
    (signExperiment u).real {b} = BanditRLProof.FixedRegression.signMass u b := by
  have h : 0 ≤ BanditRLProof.FixedRegression.signMass u b := (sign_chance_pos u hu b).le
  unfold Measure.real signExperiment BanditRLProof.Exp3.finiteActionMeasure
  rw [Fintype.sum_bool]
  cases b <;> simp [Measure.add_apply, ENNReal.toReal_ofReal h]

theorem sign_law_expectation (u : ℝ) (hu : |u| ≤ 1/2) :
    (∫ b, BanditRLProof.FixedRegression.rewardSign b ∂signExperiment u) = u := by
  rw [signExperiment,BanditRLProof.Exp3.integral_finiteActionMeasure_eq_sum _ _
    (sign_law_distribution u hu)]
  exact BanditRLProof.FixedRegression.reward_mean u

end BanditRLProof.RL.AngularLower
