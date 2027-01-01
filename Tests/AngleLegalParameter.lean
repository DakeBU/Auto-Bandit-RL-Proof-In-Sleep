import BanditRLProof.RL.AngleLegalParameter
import Tests.AngleParameter
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleLegalParameterCanary

open BanditRLProof.RL.AngularLower Tests.AngleParameterCanary

theorem maximizer (θ : Fin 1 → ℝ) :
    IsGreatest ((fun x => pairWeight 2 θ ⬝ᵥ x) '' pairChoices 2) (1/2:ℝ) :=
  (pair_legal 2 (by decide) _ ⟨θ,rfl⟩).1

theorem same_parameters :
    ∀ᵐ w ∂pairPrior 3, ∀ x ∈ pairChoices 3, |w ⬝ᵥ x| ≤ 1/2 := by
  filter_upwards [pair_prior_legal 3 (by decide)] with w hw
  exact hw.2

theorem odd_supremum (θ : Fin 2 → ℝ) :
    sSup ((fun x => pairWeight 5 θ ⬝ᵥ x) '' pairChoices 5) = 1/2 :=
  pair_best_value 5 (by decide) _ ⟨θ,rfl⟩

theorem simultaneous_center :
    ∀ᵐ w ∂pairPrior 6, ∀ x ∈ pairChoices 6,
      (∫ b, BanditRLProof.FixedRegression.rewardSign b - w ⬝ᵥ x ∂signExperiment (w ⬝ᵥ x)) = 0 := by
  filter_upwards [pair_reward_law 6 (by decide)] with w hw
  exact fun x hx => (hw x hx).2.2.1

theorem simultaneous_noise :
    ∀ᵐ w ∂pairPrior 2, ∀ x ∈ pairChoices 2, ProbabilityTheory.HasSubgaussianMGF
      (fun b => BanditRLProof.FixedRegression.rewardSign b - w ⬝ᵥ x) 1 (signExperiment (w ⬝ᵥ x)) := by
  filter_upwards [pair_reward_law 2 (by decide)] with w hw
  exact fun x hx => (hw x hx).2.2.2

end Tests.AngleLegalParameterCanary
