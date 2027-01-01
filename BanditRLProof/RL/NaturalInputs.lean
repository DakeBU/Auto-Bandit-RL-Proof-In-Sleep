import BanditRLProof.RL.LockedImprovement
import BanditRLProof.RL.PenroseExistence
import BanditRLProof.RL.FisherKernel

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 121, 125–126.
Choose the unique Moore–Penrose inverse. Normalize discounted state visitation and center advantage scaled by the discount gap.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def penroseInverse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  Classical.choose (penrose_exists F).exists

def policyVisits {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (θ : S → A → ℝ) : S → ℝ :=
  letI := softmax_table_markov θ
  visits (planMass P γ ρ (softmaxTable θ))

def discountedAdvantage {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (r : S × A → ℝ)
    (θ : S → A → ℝ) : EuclideanSpace ℝ (S × A) :=
  letI := softmax_table_markov θ
  tableVector (fun s a => (1-γ)⁻¹ * advantage P r γ (softmaxTable θ) (s,a))

theorem penrose_inverse_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (F : E →ₗ[ℝ] E) :
    PenrosePair F (penroseInverse F) := by
  exact Classical.choose_spec (penrose_exists F).exists

theorem policy_visits_law {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (θ : S → A → ℝ) :
    (∀ s, 0 ≤ policyVisits P ρ γ θ s) ∧ ∑ s, policyVisits P ρ γ θ s = 1 := by
  letI := softmax_table_markov θ
  have h := average_flow P (softmaxTable θ) hγ hlt ρ
  refine ⟨fun s => sum_nonneg fun a _ => h.1.1 (s,a), ?_⟩
  simpa only [policyVisits, visits, Fintype.sum_prod_type] using h.2.1

theorem discounted_advantage_center {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (s : S) :
    logitRowMean θ (discountedAdvantage P γ r θ) s = 0 := by
  letI := softmax_table_markov θ
  have h := advantage_center P (softmaxTable θ) γ hγ hlt r hr s
  simp only [softmax_table_mass] at h
  change ∑ a, softmaxProbability (θ s) a *
    ((1-γ)⁻¹ * advantage P r γ (softmaxTable θ) (s,a)) = 0
  simp_rw [mul_left_comm (softmaxProbability (θ s) _) (1-γ)⁻¹]
  rw [← Finset.mul_sum, h, mul_zero]

end BanditRLProof.PolicyGradient
