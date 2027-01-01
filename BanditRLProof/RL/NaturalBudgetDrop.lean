import BanditRLProof.RL.NaturalRowBudget

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–128.
Weight the row drop by the discounted state visits of a fixed stationary comparator from the training law. A zero comparator weight removes the entire row.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def comparatorBudget {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ)
    (π : Kernel S A) [IsMarkovKernel π] (θ : S → A → ℝ) : ℝ :=
  ∑ s, visits (planMass P γ ρ π) s * actionBudget P γ r η π θ s

theorem comparator_budget_bounds {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (π : Kernel S A) [IsMarkovKernel π]
    (θ : S → A → ℝ) :
    0 ≤ comparatorBudget P ρ γ r η π θ ∧
      comparatorBudget P ρ γ r η π 0 ≤ Real.log (Fintype.card A : ℝ) / η + 1 / (1-γ)^2 := by
  have flow := average_flow P π hγ hlt ρ
  have hd (s : S) : 0 ≤ visits (planMass P γ ρ π) s :=
    sum_nonneg fun a _ => flow.1.1 (s,a)
  have hs : ∑ s, visits (planMass P γ ρ π) s = 1 := by
    simpa only [Fintype.sum_prod_type, visits] using flow.2.1
  constructor
  · exact sum_nonneg fun s _ => mul_nonneg (hd s)
      (action_budget_nonneg P γ hγ hlt r hr η hη π θ s)
  · apply le_trans (sum_le_sum (s := Finset.univ) fun s _ =>
      mul_le_mul_of_nonneg_left (action_budget_initial P γ hγ hlt r hr η hη π s) (hd s))
    rw [← Finset.sum_mul, hs, one_mul]

theorem natural_budget_drop {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (π : Kernel S A) [IsMarkovKernel π]
    (θ : S → A → ℝ) :
    primalCost ρ (stateValue P π r γ) - logitReturn P ρ γ r θ ≤
      comparatorBudget P ρ γ r η π θ -
        comparatorBudget P ρ γ r η π (naturalStep P ρ γ r η θ) := by
  letI := softmax_table_markov θ
  unfold logitReturn comparatorBudget
  rw [initial_objective P (softmaxTable θ) ρ γ hγ hlt r hr,
    stationary_difference P r γ ρ π hr hγ hlt (softmaxTable θ),
    Fintype.sum_prod_type, Finset.sum_div, ← Finset.sum_sub_distrib]
  apply sum_le_sum
  intro s _
  simp only [discounted_factor P π ρ γ hγ hlt, mul_assoc, ← Finset.mul_sum,
    mul_div_assoc, ← mul_sub]
  have hd : 0 ≤ visits (planMass P γ ρ π) s :=
    sum_nonneg fun a _ => (average_flow P π hγ hlt ρ).1.1 (s,a)
  rcases hd.eq_or_lt with hz | hs
  · simp [← hz]
  · exact mul_le_mul_of_nonneg_left (natural_comparator_row P ρ γ hγ hlt r hr η hη θ π s
      (comparator_visits_supported P ρ γ hγ hlt θ π s hs)) hd

end BanditRLProof.PolicyGradient
