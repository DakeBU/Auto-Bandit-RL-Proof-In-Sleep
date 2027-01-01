import BanditRLProof.RL.NaturalImprovement

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 125–128.
The training start always qualifies. Prove the pointwise bound on visited states and refute unrestricted averaging at a separate self-loop with the actual inverse step.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem lemma_10_7_same_start {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (θ : S → A → ℝ) :
    0 ≤ (1-γ) / η * (∑ s, ρ.real {s} * naturalLogZ P γ r η θ s) ∧
      (1-γ) / η * (∑ s, ρ.real {s} * naturalLogZ P γ r η θ s) ≤
        logitReturn P ρ γ r (naturalStep P ρ γ r η θ) - logitReturn P ρ γ r θ := by
  letI := softmax_table_markov θ
  exact lemma_10_7_supported P ρ γ hγ hlt r hr η hη θ ρ
    (visit_positive P (softmaxTable θ) ρ γ hγ hlt)

theorem natural_state_gain {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (θ : S → A → ℝ)
    (s : S) (hs : 0 < policyVisits P ρ γ θ s) :
    letI := softmax_table_markov θ
    letI := softmax_table_markov (naturalStep P ρ γ r η θ)
    (1-γ) / η * naturalLogZ P γ r η θ s ≤
      stateValue P (softmaxTable (naturalStep P ρ γ r η θ)) r γ s -
        stateValue P (softmaxTable θ) r γ s := by
  letI := softmax_table_markov θ
  letI := softmax_table_markov (naturalStep P ρ γ r η θ)
  have h := (visited_improvement P ρ γ hγ hlt r hr η hη θ (Measure.dirac s)).2
  have e : (∑ u, (Measure.dirac s).real {u} * visitedLogZ P ρ γ r η θ u) =
      naturalLogZ P γ r η θ s := by
    exact (start_at_point s (visitedLogZ P ρ γ r η θ)).trans (if_pos hs)
  unfold logitReturn at h
  rwa [e, initial_objective P _ _ γ hγ hlt r hr, initial_objective P _ _ γ hγ hlt r hr,
    start_at_point, start_at_point] at h

theorem locked_actual_gain_failure (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) :
    let η := Real.log 2
    let μ := Measure.dirac true
    let w := naturalStep P (Measure.dirac false) (1/2) lockedPay η 0
    logitReturn P μ (1/2) lockedPay w - logitReturn P μ (1/2) lockedPay 0 <
      (1-1/2) / η * (∑ s, μ.real {s} * naturalLogZ P (1/2) lockedPay η 0 s) := by
  exact locked_improvement_obstruction P hP
    (penroseInverse (logitFisher (0 : Bool → Bool → ℝ)
      (policyVisits P (Measure.dirac false) (1/2) 0)))

end BanditRLProof.PolicyGradient
