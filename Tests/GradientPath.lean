import BanditRLProof.RL.GradientPath
import Tests.GradientScore
import Tests.GradientOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.GradientPathCanary

open BanditRLProof.PolicyGradient Tests.GradientScoreCanary Tests.GradientOccupationCanary

def actorLaw {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] (v : Θ) : Measure (ℕ → Unit × Bool) :=
  paths (transition sourceUnit (actor v 0)) (choose (actor v 0) ∘ₘ Measure.dirac ())

theorem sample_integrable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    Integrable (fun ω => ∑' t : ℕ, γ^t •
      (futurePay firstPrize γ t ω • scoreVector (actor v) 0 (ω t))) (actorLaw v) :=
  (gradient_means sourceUnit (Measure.dirac ()) γ hg hl firstPrize valid_prize (actor v) 0).1

theorem action_vector {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    (∫ ω, ∑' t : ℕ, γ^t • (actionValue sourceUnit (actor v 0) firstPrize γ (ω t) •
      scoreVector (actor v) 0 (ω t)) ∂actorLaw v) = (1-γ)⁻¹ • ((1:ℝ)/2) • v := by
  have h := theorem_9_4_path sourceUnit (Measure.dirac ()) γ hg hl firstPrize valid_prize
    (actor v) 0 (smooth_actor v 0)
  exact h.unique (response_vector v γ hg hl)

theorem centered_vector {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1) :
    ((1-γ)⁻¹ • ∑ x, planMass sourceUnit γ (Measure.dirac ()) (actor v 0) x •
      (advantage sourceUnit firstPrize γ (actor v 0) x • scoreVector (actor v) 0 x)) =
      (1-γ)⁻¹ • ((1:ℝ)/2) • v := by
  have h := theorem_9_4_advantage sourceUnit (Measure.dirac ()) γ hg hl firstPrize valid_prize
    (actor v) 0 (smooth_actor v 0)
  exact h.unique (response_vector v γ hg hl)

theorem no_future {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (v : Θ) :
    gradient (actorTotal v 0) 0 = ((1:ℝ)/2) • v := by
  simpa using (response_vector v 0 le_rfl zero_lt_one).gradient

end Tests.GradientPathCanary
