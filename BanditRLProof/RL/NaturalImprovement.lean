import BanditRLProof.RL.NaturalGainAverage

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119, 125–128.
For positive rates prove the masked lower bound and monotonicity for arbitrary evaluation starts. Recover the unmasked inequality under support inclusion.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem visited_improvement {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (θ : S → A → ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    0 ≤ (1-γ) / η * (∑ s, μ.real {s} * visitedLogZ P ρ γ r η θ s) ∧
      (1-γ) / η * (∑ s, μ.real {s} * visitedLogZ P ρ γ r η θ s) ≤
        logitReturn P μ γ r (naturalStep P ρ γ r η θ) - logitReturn P μ γ r θ := by
  constructor
  · exact mul_nonneg (div_nonneg (sub_pos.mpr hlt).le hη.le) (sum_nonneg fun s _ =>
      mul_nonneg measureReal_nonneg (visited_log_nonneg P ρ γ hγ hlt r hr η θ s))
  · rw [div_mul_eq_mul_div, div_le_iff₀ hη, mul_comm _ η]
    exact (visit_log_comparison P ρ γ hγ hlt r hr η θ _ μ).trans
      (natural_occupancy_gain P ρ γ hγ hlt r hr η θ μ)

theorem natural_monotone {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (θ : S → A → ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    logitReturn P μ γ r θ ≤ logitReturn P μ γ r (naturalStep P ρ γ r η θ) := by
  have h := visited_improvement P ρ γ hγ hlt r hr η hη θ μ
  exact sub_nonneg.mp (h.1.trans h.2)

theorem lemma_10_7_supported {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (θ : S → A → ℝ)
    (μ : Measure S) [IsProbabilityMeasure μ]
    (hs : ∀ s, 0 < μ.real {s} → 0 < policyVisits P ρ γ θ s) :
    0 ≤ (1-γ) / η * (∑ s, μ.real {s} * naturalLogZ P γ r η θ s) ∧
      (1-γ) / η * (∑ s, μ.real {s} * naturalLogZ P γ r η θ s) ≤
        logitReturn P μ γ r (naturalStep P ρ γ r η θ) - logitReturn P μ γ r θ := by
  have h := visited_improvement P ρ γ hγ hlt r hr η hη θ μ
  have e : (∑ s, μ.real {s} * visitedLogZ P ρ γ r η θ s) =
      ∑ s, μ.real {s} * naturalLogZ P γ r η θ s := by
    apply sum_congr rfl
    intro s _
    rcases (show 0 ≤ μ.real {s} from measureReal_nonneg).eq_or_lt with hm | hm
    · rw [← hm, zero_mul, zero_mul]
    · simp only [visitedLogZ, if_pos (hs s hm)]
  rwa [e] at h

end BanditRLProof.PolicyGradient
