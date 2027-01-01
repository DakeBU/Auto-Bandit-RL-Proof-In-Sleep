import BanditRLProof.RL.ClosedVisitFlow

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapters 1, 9 and 10, pp. 16–17, 112, 119, 127–128.
A stationary comparator from the same start visits only states reachable under the current softmax policy. Two finite logit tables have the same visited set.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem softmax_flow_support {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (θ : S → A → ℝ) (μ : Measure S)
    (hi : ∀ s, 0 < μ.real {s} → 0 < policyVisits P ρ γ θ s)
    (d : S × A → ℝ) (hd : inPoly P γ μ d) (s : S) (hs : 0 < visits d s) :
    0 < policyVisits P ρ γ θ s := by
  exact closed_flow_support P μ γ hγ hlt d hd (policyVisits P ρ γ θ)
    (visited_successor_positive P ρ γ hγ hlt θ) hi s hs

theorem comparator_visits_supported {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (θ : S → A → ℝ)
    (π : Kernel S A) [IsMarkovKernel π]
    (s : S) (hs : 0 < visits (planMass P γ ρ π) s) :
    0 < policyVisits P ρ γ θ s := by
  letI := softmax_table_markov θ
  exact softmax_flow_support P ρ γ hγ hlt θ ρ
    (visit_positive P (softmaxTable θ) ρ γ hγ hlt) _ (average_flow P π hγ hlt ρ).1 s hs

theorem softmax_visit_iff {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (θ : S → A → ℝ) (w : S → A → ℝ) (s : S) :
    0 < policyVisits P ρ γ θ s ↔ 0 < policyVisits P ρ γ w s := by
  letI := softmax_table_markov θ
  letI := softmax_table_markov w
  exact ⟨comparator_visits_supported P ρ γ hγ hlt w (softmaxTable θ) s,
    comparator_visits_supported P ρ γ hγ hlt θ (softmaxTable w) s⟩

end BanditRLProof.PolicyGradient
