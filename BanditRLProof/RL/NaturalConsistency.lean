import BanditRLProof.RL.NaturalInputs

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
Compute the actual return gradient in Euclidean coordinates. One preimage under the Fisher operator is the scaled advantage.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem vector_return_differentiable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) :
    DifferentiableAt ℝ (tableObjective (logitReturn P ρ γ r)) (tableVector θ) := by
  letI : ∀ z : S → A → ℝ, IsMarkovKernel (softmaxTable z) := softmax_table_markov
  apply table_objective_differentiable
  let D := fun x : S × A => fderiv ℝ (fun z => (softmaxTable z x.1).real {x.2}) θ
  exact (score_advantage_derivative P ρ γ hγ hlt r hr softmaxTable θ D
    (logit_entry θ)).differentiableAt

theorem vector_return_coordinate {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (s : S) (a : A) :
    gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ) (s,a) =
      policyVisits P ρ γ θ s * softmaxProbability (θ s) a * discountedAdvantage P γ r θ (s,a) := by
  letI := softmax_table_markov θ
  rw [gradient_table_vector _ θ (vector_return_differentiable P ρ γ hγ hlt r hr θ)]
  change deriv (fun t : ℝ => logitReturn P ρ γ r (θ + t • logitUnit s a)) 0 =
    visits (planMass P γ ρ (softmaxTable θ)) s * softmaxProbability (θ s) a *
      ((1-γ)⁻¹ * advantage P r γ (softmaxTable θ) (s,a))
  rw [(lemma_10_2 P ρ γ hγ hlt r hr θ s a).deriv]
  ring

theorem fisher_consistency {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) :
    logitFisher θ (policyVisits P ρ γ θ) (discountedAdvantage P γ r θ) =
      gradient (tableObjective (logitReturn P ρ γ r)) (tableVector θ) := by
  ext ⟨s,a⟩
  rw [fisher_action, discounted_advantage_center P γ hγ hlt r hr θ s, sub_zero,
    vector_return_coordinate P ρ γ hγ hlt r hr θ s a]

end BanditRLProof.PolicyGradient
