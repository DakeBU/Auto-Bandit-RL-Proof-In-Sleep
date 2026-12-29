import BanditRLProof.RL.MismatchProbability

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
Use the actual discounted return interval. The normalized penalty vanishes for any uniform policy, even when the initial logits are nonzero.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem logit_return_bounds {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (θ : S → A → ℝ) :
    logitReturn P μ γ r θ ∈ Set.Icc 0 (1 / (1-γ)) := by
  letI := softmax_table_markov θ
  let ν := paths (transition P (softmaxTable θ)) (choose (softmaxTable θ) ∘ₘ μ)
  have hi := pathReturn_integrable (measurable_of_countable r) hr hγ hlt ν
  change (∫ ω, pathReturn r γ ω ∂ν) ∈ Set.Icc 0 _
  refine ⟨integral_nonneg fun ω => (pathReturn_bounds hr hγ hlt ω).1, ?_⟩
  have h := integral_mono hi (integrable_const ((1-γ)⁻¹))
    (fun ω => (pathReturn_bounds hr hγ hlt ω).2)
  simpa [one_div] using h

theorem uniform_penalty_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (J : (S → A → ℝ) → ℝ) (κ : ℝ) (θ : S → A → ℝ)
    (hu : ∀ s a, softmaxProbability (θ s) a = 1 / (Fintype.card A : ℝ)) :
    barrierObjective J κ θ = J θ := by
  have h (s : S) : uniformRowKL (θ s) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    rw [hu, div_self (by positivity), Real.log_one, mul_zero]
  simp [barrier_average, h]

theorem uniform_barrier_gap {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ : ℝ) (hk : 0 ≤ κ) (θ : S → A → ℝ)
    (hu : ∀ s a, softmaxProbability (θ s) a = 1 / (Fintype.card A : ℝ)) (z : S → A → ℝ) :
    barrierObjective (logitReturn P μ γ r) κ z - barrierObjective (logitReturn P μ γ r) κ θ ≤
      1 / (1-γ) := by
  rw [uniform_penalty_zero _ _ _ hu]
  have ha := (barrier_bounds (logitReturn P μ γ r) κ hk z).1
  exact (sub_le_self _ (logit_return_bounds P μ γ hγ hlt r hr θ).1).trans
    (ha.trans (logit_return_bounds P μ γ hγ hlt r hr z).2)

end BanditRLProof.PolicyGradient
