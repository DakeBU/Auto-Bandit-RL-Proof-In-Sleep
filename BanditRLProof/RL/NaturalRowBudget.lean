import BanditRLProof.RL.CoveredImprovement
import BanditRLProof.RL.ComparatorVisits

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–128.
Control a visited row by a drop in relative entropy and the remaining value gap to the ceiling. Include deterministic comparators and zero logits.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def actionBudget {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (r : S × A → ℝ) (η : ℝ)
    (π : Kernel S A) [IsMarkovKernel π] (θ : S → A → ℝ) (s : S) : ℝ :=
  letI := softmax_table_markov θ
  actionKL (fun a => (π s).real {a}) (θ s) / η +
    ((1-γ)⁻¹ - stateValue P (softmaxTable θ) r γ s) / (1-γ)

theorem action_budget_nonneg {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (π : Kernel S A) [IsMarkovKernel π]
    (θ : S → A → ℝ) (s : S) :
    0 ≤ actionBudget P γ r η π θ s := by
  letI := softmax_table_markov θ
  exact add_nonneg
    (div_nonneg (actionKL_nonneg (fun a => (π s).real {a}) (θ s)
      (fun _ => measureReal_nonneg) (by simp)) hη.le)
    (div_nonneg (sub_nonneg.mpr (state_interval P (softmaxTable θ) γ hγ hlt r hr s).2)
      (sub_nonneg.mpr hlt.le))

theorem action_budget_initial {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (π : Kernel S A) [IsMarkovKernel π]
    (s : S) :
    actionBudget P γ r η π 0 s ≤ Real.log (Fintype.card A : ℝ) / η + 1 / (1-γ)^2 := by
  letI := softmax_table_markov (0 : S → A → ℝ)
  have hd := sub_pos.mpr hlt
  apply add_le_add
  · exact div_le_div_of_nonneg_right (actionKL_initial_bound (fun a => (π s).real {a})
      (fun _ => measureReal_nonneg) (by simp)) hη.le
  · apply le_trans (div_le_div_of_nonneg_right
      (sub_le_self _ (state_interval P (softmaxTable (0 : S → A → ℝ)) γ hγ hlt r hr s).1) hd.le)
    rw [← one_div, div_div, sq]

theorem natural_comparator_row {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (θ : S → A → ℝ)
    (π : Kernel S A) [IsMarkovKernel π]
    (s : S) (hs : 0 < policyVisits P ρ γ θ s) :
    letI := softmax_table_markov θ
    (∑ a, (π s).real {a} * advantage P r γ (softmaxTable θ) (s,a)) / (1-γ) ≤
      actionBudget P γ r η π θ s - actionBudget P γ r η π (naturalStep P ρ γ r η θ) s := by
  classical
  letI := softmax_table_markov θ
  letI := softmax_table_markov (naturalStep P ρ γ r η θ)
  have hd := sub_pos.mpr hlt
  have ht := natural_policy_supported P ρ γ hγ hlt r hr η θ s hs
  have he := tilt_comparator_identity (θ s) (naturalStep P ρ γ r η θ s)
    (fun a => advantage P r γ (softmaxTable θ) (s,a)) (η / (1-γ)) ht
    (fun a => (π s).real {a}) (fun _ => measureReal_nonneg) (by simp)
  have hg := natural_state_gain P ρ γ hγ hlt r hr η hη θ s hs
  unfold naturalLogZ at hg
  unfold actionBudget
  dsimp only at he hg ⊢
  field_simp at he hg ⊢
  linarith only [congrArg (fun x : ℝ => (1-γ)*x) he, mul_le_mul_of_nonneg_left hg hd.le]

end BanditRLProof.PolicyGradient
