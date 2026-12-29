import BanditRLProof.RL.ScoreReturn
import Tests.SupportedScore
import Tests.ScoreCentering
import Tests.ScoreOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.ScoreReturnCanary

open BanditRLProof.PolicyGradient Tests.SupportedScoreCanary Tests.ScoreCenteringCanary Tests.ScoreOccupationCanary

def lawTrial (z : ℝ) : Measure (ℕ → Unit × Bool) :=
  paths (transition resetTrial (draw z)) (choose (draw z) ∘ₘ Measure.dirac ())

theorem zero_sensitivity (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    HasDerivAt (objectiveTrial γ) 0 0 := by
  have h := (score_advantage_derivative resetTrial (Measure.dirac ()) γ hg hl
    payoffBit payoff_range draw 0 (differential 0) (motion 0)).hasDerivAt
  have hs (x : Unit × Bool) : supportedScore draw 0 x = 0 := by
    rcases x with ⟨⟨⟩,_|_⟩
    · rw [(score_on_support draw 0 ((),false) _ (motion 0 ((),false)) (by
        rw [draw_mass]
        norm_num [chance])).2]
      simp [differential, velocity]
    · exact absent_score
  simpa [objectiveTrial, hs] using h

theorem sampled_response (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    (∫ ω, ∑' t : ℕ, γ^t • (futurePay payoffBit γ t ω •
      supportedScore draw 1 (ω t)) ∂lawTrial 1) 1 = (1-γ)⁻¹ * (1/2) := by
  have h := (score_return_derivative resetTrial (Measure.dirac ()) γ hg hl
    payoffBit payoff_range draw 1 (differential 1) (motion 1)).hasDerivAt
  exact h.unique (discounted_response γ hg hl)

theorem sampled_half :
    (∫ ω, ∑' t : ℕ, ((1:ℝ)/2)^t • (futurePay payoffBit (1/2) t ω •
      supportedScore draw 1 (ω t)) ∂lawTrial 1) 1 = 1 := by
  rw [sampled_response _ (by norm_num) (by norm_num)]
  norm_num

theorem expected_action_response (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    (∫ ω, ∑' t : ℕ, γ^t • (actionValue resetTrial (draw 1) payoffBit γ (ω t) •
      supportedScore draw 1 (ω t)) ∂lawTrial 1) 1 = (1-γ)⁻¹ * (1/2) := by
  have h := (score_path_derivative resetTrial (Measure.dirac ()) γ hg hl
    payoffBit payoff_range draw 1 (differential 1) (motion 1)).hasDerivAt
  exact h.unique (discounted_response γ hg hl)

end Tests.ScoreReturnCanary
