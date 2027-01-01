import BanditRLProof.RL.ScoreOccupation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Theorem 9.4 and Lemma 9.5 in continuous-dual form. Identify the derivative by the advantage average, the discounted action-value series and the sampled future returns. The raw undiscounted score series is separate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem score_advantage_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) :
    HasFDerivAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ)
      ((1-γ)⁻¹ • ∑ x, planMass P γ μ (π θ) x •
        (advantage P r γ (π θ) x • supportedScore π θ x)) θ := by
  have h := score_occupation_derivative P μ γ hγ hlt r hr π θ D hd
  rw [advantage_shift P (π θ) μ γ hγ hlt r (supportedScore π θ)
    (supported_center π θ D hd)] at h
  exact h

theorem score_path_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    HasFDerivAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ)
      (∫ ω, ∑' t : ℕ, γ^t • (actionValue P (π θ) r γ (ω t) • supportedScore π θ (ω t)) ∂ν) θ := by
  dsimp only
  rw [vector_occupation P (π θ) μ γ hγ hlt
    (fun x => actionValue P (π θ) r γ x • supportedScore π θ x)]
  exact score_occupation_derivative P μ γ hγ hlt r hr π θ D hd

theorem score_return_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    HasFDerivAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ)
      (∫ ω, ∑' t : ℕ, γ^t • (futurePay r γ t ω • supportedScore π θ (ω t)) ∂ν) θ := by
  have h := (centered_means P (π θ) μ γ hγ hlt r hr (supportedScore π θ)
    (supported_center π θ D hd)).1
  dsimp only at h ⊢
  rw [h]
  exact score_path_derivative P μ γ hγ hlt r hr π θ D hd

end BanditRLProof.PolicyGradient
