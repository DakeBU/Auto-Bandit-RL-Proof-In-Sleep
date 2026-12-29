import BanditRLProof.RL.NaturalRows

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
Keep the coefficient on advantage separate from that on the offset. Apply softmax to a positively visited row.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem natural_step_supported {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (s : S) (hs : 0 < policyVisits P ρ γ θ s) (a : A) :
    letI := softmax_table_markov θ
    naturalStep P ρ γ r η θ s a = θ s a + η / (1-γ) * advantage P r γ (softmaxTable θ) (s,a) + η * logitRowMean θ (naturalDirection P ρ γ r θ) s := by
  letI := softmax_table_markov θ
  rw [natural_step_coordinate, natural_direction_supported P ρ γ hγ hlt r hr θ s hs]
  change θ s a + η * ((1-γ)⁻¹ * advantage P r γ (softmaxTable θ) (s,a) +
    logitRowMean θ (naturalDirection P ρ γ r θ) s) = _
  ring

theorem natural_policy_supported {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (s : S) (hs : 0 < policyVisits P ρ γ θ s) (a : A) :
    letI := softmax_table_markov θ
    softmaxProbability (naturalStep P ρ γ r η θ s) a =
        softmaxProbability (θ s) a * Real.exp (η / (1-γ) * advantage P r γ (softmaxTable θ) (s,a)) /
          rowPartition (θ s) (fun i => advantage P r γ (softmaxTable θ) (s,i)) (η / (1-γ)) := by
  letI := softmax_table_markov θ
  have row := funext (natural_step_supported P ρ γ hγ hlt r hr η θ s hs)
  rw [row]
  exact probability_tilt (θ s) (fun i => advantage P r γ (softmaxTable θ) (s,i))
    (η / (1-γ)) (η * logitRowMean θ (naturalDirection P ρ γ r θ) s) a

end BanditRLProof.PolicyGradient
