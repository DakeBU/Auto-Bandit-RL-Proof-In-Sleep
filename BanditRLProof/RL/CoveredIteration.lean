import BanditRLProof.RL.NaturalTilt

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
Recover both assertions of Lemma 10.6 under positive visitation. The self-loop counterexample evaluates the Moore–Penrose pseudoinverse step.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem lemma_10_6_covered {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (hvisit : ∀ s, 0 < policyVisits P ρ γ θ s) :
    letI := softmax_table_markov θ
    (∃ v : S → ℝ, ∀ s a,
      naturalStep P ρ γ r η θ s a = θ s a + η / (1-γ) * advantage P r γ (softmaxTable θ) (s,a) + η * v s) ∧
      ∀ s a, softmaxProbability (naturalStep P ρ γ r η θ s) a =
        softmaxProbability (θ s) a * Real.exp (η / (1-γ) * advantage P r γ (softmaxTable θ) (s,a)) /
          rowPartition (θ s) (fun i => advantage P r γ (softmaxTable θ) (s,i)) (η / (1-γ)) := by
  refine ⟨⟨logitRowMean θ (naturalDirection P ρ γ r θ), fun s =>
    natural_step_supported P ρ γ hγ hlt r hr η θ s (hvisit s)⟩, fun s =>
      natural_policy_supported P ρ γ hγ hlt r hr η θ s (hvisit s)⟩

theorem lemma_10_6_full_start {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (hstart : ∀ s, 0 < ρ.real {s}) :
    letI := softmax_table_markov θ
    (∃ v : S → ℝ, ∀ s a,
      naturalStep P ρ γ r η θ s a = θ s a + η / (1-γ) * advantage P r γ (softmaxTable θ) (s,a) + η * v s) ∧
      ∀ s a, softmaxProbability (naturalStep P ρ γ r η θ s) a =
        softmaxProbability (θ s) a * Real.exp (η / (1-γ) * advantage P r γ (softmaxTable θ) (s,a)) /
          rowPartition (θ s) (fun i => advantage P r γ (softmaxTable θ) (s,i)) (η / (1-γ)) := by
  letI := softmax_table_markov θ
  apply lemma_10_6_covered P ρ γ hγ hlt r hr
  exact fun s => visit_positive P (softmaxTable θ) ρ γ hγ hlt s (hstart s)

theorem locked_natural_offset (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) :
    let η := Real.log 2
    let z := naturalStep P (Measure.dirac false) (1/2) lockedPay (Real.log 2) 0
    ¬ ∃ v : Bool → ℝ, ∀ s a, z s a = η / (1-1/2) * lockedAdv P s a + η * v s := by
  exact locked_no_offset P hP
    (penroseInverse (logitFisher 0 (policyVisits P (Measure.dirac false) (1/2) 0)))

theorem locked_natural_policy (P : Kernel (Bool × Bool) Bool) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac x.1) :
    let c := Real.log 2 / (1-1/2)
    let z := naturalStep P (Measure.dirac false) (1/2) lockedPay (Real.log 2) 0
    let Z := rowPartition (0 : Bool → ℝ) (lockedAdv P true) c
    softmaxProbability (z true) true = 1/2 ∧
      softmaxProbability (0 : Bool → ℝ) true * Real.exp (c * lockedAdv P true true) / Z = 4/5 := by
  exact locked_policy_obstruction P hP
    (penroseInverse (logitFisher 0 (policyVisits P (Measure.dirac false) (1/2) 0)))

end BanditRLProof.PolicyGradient
