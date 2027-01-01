import BanditRLProof.RL.ScoreOccupation
import Tests.SupportedScore
import Tests.ScoreCentering
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.ScoreOccupationCanary

open BanditRLProof.PolicyGradient Tests.SupportedScoreCanary Tests.ScoreCenteringCanary

def resetTrial : Kernel (Unit × Bool) Unit := Kernel.const _ (Measure.dirac ())

instance reset_trial_markov : IsMarkovKernel resetTrial := by unfold resetTrial; infer_instance

def payoffBit (x : Unit × Bool) : ℝ := if x.2 then 1 else 0

theorem payoff_range (x) : payoffBit x ∈ Set.Icc 0 1 := by
  unfold payoffBit
  split <;> simp

theorem single_mass (z γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    visits (planMass resetTrial γ (Measure.dirac ()) (draw z)) () = 1 := by
  have h := (average_flow resetTrial (draw z) hg hl (Measure.dirac ())).2.1
  rw [Fintype.sum_prod_type] at h
  simpa [visits] using h

theorem fair_stationary (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) (x : Unit × Bool) :
    planMass resetTrial γ (Measure.dirac ()) (draw 1) x = 1/2 := by
  obtain ⟨⟨⟩,a⟩ := x
  rw [discounted_factor resetTrial (draw 1) _ γ hg hl, single_mass 1 γ hg hl, one_mul]
  exact fair_mass ((),a)

theorem value_gap (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    actionValue resetTrial (draw 1) payoffBit γ ((),true) -
      actionValue resetTrial (draw 1) payoffBit γ ((),false) = 1 := by
  rw [(stationary_consistency resetTrial (draw 1) payoff_range hg hl).2,
    (stationary_consistency resetTrial (draw 1) payoff_range hg hl).2]
  simp [payoffBit, resetTrial]

def objectiveTrial (γ z : ℝ) : ℝ :=
  expected (transition resetTrial (draw z)) (choose (draw z) ∘ₘ Measure.dirac ()) payoffBit γ

theorem discounted_response (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    HasDerivAt (objectiveTrial γ) ((1-γ)⁻¹ * (1/2)) 1 := by
  have h := (score_occupation_derivative resetTrial (Measure.dirac ()) γ hg hl
    payoffBit payoff_range draw 1 (differential 1) (motion 1)).hasDerivAt
  unfold objectiveTrial
  convert h using 1
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply, smul_eq_mul,
    score_unit, fair_stationary γ hg hl, Fintype.sum_prod_type]
  congr 1
  simp
  linear_combination -1 / 2 * value_gap γ hg hl

end Tests.ScoreOccupationCanary
