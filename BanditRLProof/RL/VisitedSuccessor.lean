import BanditRLProof.RL.NaturalInputs
import BanditRLProof.RL.PolicyFactor

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapters 1, 9 and 10, pp. 16–17, 112, 119, 127–128.
Bound each incoming contribution by state visitation. Positive softmax visits propagate along every positive discounted transition.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem discount_edge_lower {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1)
    (d : S × A → ℝ) (hd : inPoly P γ μ d) (x : S × A) (y : S) :
    γ * (P x).real {y} * d x ≤ visits d y := by
  rw [hd.2 y, mul_assoc]
  apply le_add_of_nonneg_of_le (mul_nonneg (sub_nonneg.mpr hlt.le) measureReal_nonneg)
  exact mul_le_mul_of_nonneg_left (single_le_sum
    (f := fun z => (P z).real {y} * d z)
    (fun z _ => mul_nonneg measureReal_nonneg (hd.1 z)) (mem_univ x)) hγ

theorem visited_action_positive {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (θ : S → A → ℝ) (s : S) (hs : 0 < policyVisits P ρ γ θ s) (a : A) :
    letI := softmax_table_markov θ
    0 < planMass P γ ρ (softmaxTable θ) (s,a) := by
  letI := softmax_table_markov θ
  rw [discounted_factor P (softmaxTable θ) ρ γ hγ hlt, softmax_table_mass]
  exact mul_pos hs (softmaxProbability_pos _ _)

theorem visited_successor_positive {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (θ : S → A → ℝ) (x : S × A) (y : S)
    (hx : 0 < policyVisits P ρ γ θ x.1) (he : 0 < γ * (P x).real {y}) :
    0 < policyVisits P ρ γ θ y := by
  letI := softmax_table_markov θ
  have hf := (average_flow P (softmaxTable θ) hγ hlt ρ).1
  have hx' : 0 < planMass P γ ρ (softmaxTable θ) x :=
    visited_action_positive P ρ γ hγ hlt θ x.1 hx x.2
  exact (mul_pos he hx').trans_le (discount_edge_lower P ρ hγ hlt _ hf x y)

end BanditRLProof.PolicyGradient
