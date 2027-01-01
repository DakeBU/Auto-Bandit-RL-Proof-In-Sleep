import BanditRLProof.RL.TiltGain
import BanditRLProof.RL.StateEnvelope

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 125–128.
Separate the printed log term from its restriction to visited training states. Express the performance difference as an average of the old advantages under the new policy.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def naturalLogZ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (θ : S → A → ℝ) (s : S) : ℝ :=
  letI := softmax_table_markov θ
  Real.log (rowPartition (θ s) (fun a => advantage P r γ (softmaxTable θ) (s,a)) (η / (1-γ)))

def visitedLogZ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (θ : S → A → ℝ) (s : S) : ℝ :=
  if 0 < policyVisits P ρ γ θ s then naturalLogZ P γ r η θ s else 0

def rowAdvantage {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (r : S × A → ℝ) (θ w : S → A → ℝ) (s : S) : ℝ :=
  letI := softmax_table_markov θ
  ∑ a, softmaxProbability (w s) a * advantage P r γ (softmaxTable θ) (s,a)

theorem natural_log_nonneg {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (s : S) :
    0 ≤ naturalLogZ P γ r η θ s := by
  letI := softmax_table_markov θ
  have hz := advantage_center P (softmaxTable θ) γ hγ hlt r hr s
  simp only [softmax_table_mass] at hz
  exact Real.log_nonneg (centered_partition_ge_one (θ s)
    (fun a => advantage P r γ (softmaxTable θ) (s,a)) _ hz)

theorem visited_log_nonneg {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (s : S) :
    0 ≤ visitedLogZ P ρ γ r η θ s := by
  unfold visitedLogZ
  split
  · exact natural_log_nonneg P γ hγ hlt r hr η θ s
  · exact le_rfl

theorem return_difference_rows {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (θ w : S → A → ℝ) :
    logitReturn P μ γ r w - logitReturn P μ γ r θ =
      (∑ s, policyVisits P μ γ w s * rowAdvantage P γ r θ w s) / (1-γ) := by
  letI := softmax_table_markov θ
  letI := softmax_table_markov w
  unfold logitReturn
  rw [initial_objective P (softmaxTable w) μ γ hγ hlt r hr,
    initial_objective P (softmaxTable θ) μ γ hγ hlt r hr,
    stationary_difference P r γ μ (softmaxTable w) hr hγ hlt (softmaxTable θ),
    Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [discounted_factor P (softmaxTable w) μ γ hγ hlt, softmax_table_mass,
    mul_assoc, ← Finset.mul_sum, policyVisits, rowAdvantage]

end BanditRLProof.PolicyGradient
