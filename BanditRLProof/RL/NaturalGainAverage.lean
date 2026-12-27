import BanditRLProof.RL.NaturalLogPartition

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 125–128.
Use the true update on visited rows and the unchanged policy elsewhere. Average with the new evaluation visits before using the time-zero contribution.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem natural_row_gain {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (s : S) :
    visitedLogZ P ρ γ r η θ s ≤ η / (1-γ) * rowAdvantage P γ r θ (naturalStep P ρ γ r η θ) s := by
  letI := softmax_table_markov θ
  have hz := advantage_center P (softmaxTable θ) γ hγ hlt r hr s
  simp only [softmax_table_mass] at hz
  unfold visitedLogZ rowAdvantage
  split
  · rename_i hs
    have ht := natural_policy_supported P ρ γ hγ hlt r hr η θ s hs
    exact (tilt_gain_sandwich (θ s) (naturalStep P ρ γ r η θ s)
      (fun a => advantage P r γ (softmaxTable θ) (s,a)) (η / (1-γ)) ht hz).2
  · rename_i hs
    have he := le_antisymm (not_lt.mp hs) ((policy_visits_law P ρ γ hγ hlt θ).1 s)
    rw [(natural_step_unvisited P ρ γ r η θ s he).1, hz, mul_zero]

theorem natural_occupancy_gain {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    (∑ s, policyVisits P μ γ (naturalStep P ρ γ r η θ) s * visitedLogZ P ρ γ r η θ s) ≤
      η * (logitReturn P μ γ r (naturalStep P ρ γ r η θ) - logitReturn P μ γ r θ) := by
  let w := naturalStep P ρ γ r η θ
  rw [return_difference_rows P μ γ hγ hlt r hr]
  calc
    _ ≤ ∑ s, policyVisits P μ γ w s * (η / (1-γ) * rowAdvantage P γ r θ w s) := by
      exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (natural_row_gain P ρ γ hγ hlt r hr η θ s) ((policy_visits_law P μ γ hγ hlt w).1 s)
    _ = η * ((∑ s, policyVisits P μ γ w s * rowAdvantage P γ r θ w s) / (1-γ)) := by
      rw [Finset.sum_div, Finset.mul_sum]
      apply sum_congr rfl
      intro s _
      ring

theorem visit_log_comparison {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (η : ℝ) (θ w : S → A → ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    (1-γ) * (∑ s, μ.real {s} * visitedLogZ P ρ γ r η θ s) ≤
      ∑ s, policyVisits P μ γ w s * visitedLogZ P ρ γ r η θ s := by
  letI := softmax_table_markov w
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro s _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (visit_lower P (softmaxTable w) μ γ hγ hlt s)
    (visited_log_nonneg P ρ γ hγ hlt r hr η θ s)

end BanditRLProof.PolicyGradient
