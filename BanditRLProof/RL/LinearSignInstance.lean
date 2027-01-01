import BanditRLProof.RL.LinearRiskBound
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Specify the compact sign instance for a given dimension.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def signInstance (d : ℕ) (D : Set (Fin d → ℝ)) (ρ : Measure (Fin d → ℝ)) : Prop :=
  D.Nonempty ∧ IsCompact D ∧ IsProbabilityMeasure ρ ∧
    (∀ b, BanditRLProof.FixedRegression.rewardSign b ∈ Set.Icc (-1:ℝ) 1) ∧
    (∀ᵐ w ∂ρ, IsGreatest ((fun x => w ⬝ᵥ x) '' D) (1/2:ℝ) ∧
      ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2 ∧ IsProbabilityMeasure (signExperiment (w ⬝ᵥ x)) ∧
        (∫ b, BanditRLProof.FixedRegression.rewardSign b ∂signExperiment (w ⬝ᵥ x)) = w ⬝ᵥ x ∧
        (∫ b, BanditRLProof.FixedRegression.rewardSign b - w ⬝ᵥ x ∂signExperiment (w ⬝ᵥ x)) = 0 ∧
        ProbabilityTheory.HasSubgaussianMGF
          (fun b => BanditRLProof.FixedRegression.rewardSign b - w ⬝ᵥ x) 1 (signExperiment (w ⬝ᵥ x)))

theorem pair_sign_instance (d : ℕ) (hd : 2 ≤ d) :
    signInstance d (pairChoices d) (pairPrior d) := by
  refine ⟨pair_choices_nonempty d,pair_choices_compact d,pair_prior_probability d,
    sign_law_range,?_⟩
  filter_upwards [pair_prior_legal d hd,pair_reward_law d hd] with w hw hr
  exact ⟨hw.1,fun x hx => ⟨hw.2 x hx,hr x hx⟩⟩

end BanditRLProof.RL.AngularLower
