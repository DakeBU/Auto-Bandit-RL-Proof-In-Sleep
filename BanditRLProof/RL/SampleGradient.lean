import BanditRLProof.RL.GradientPath

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Lemma 9.5 in the finite stationary model. The sampled future estimator is integrable and its expectation equals the actual gradient. The outer partial sums keep complete future returns.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem lemma_9_5 {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    let U := fun ω : ℕ → S × A => ∑' t : ℕ, γ^t •
      (futurePay r γ t ω • scoreVector π θ (ω t))
    Integrable U ν ∧ (∫ ω, U ω ∂ν) = gradient (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ) θ := by
  obtain ⟨hu,_,e⟩ := gradient_means P μ γ hγ hlt r hr π θ
  exact ⟨hu,e.trans (theorem_9_4_path P μ γ hγ hlt r hr π θ hd).gradient.symm⟩

theorem gradient_outer_limit {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    Tendsto (fun T : ℕ => ∫ ω, ∑ t ∈ range T, γ^t •
      (futurePay r γ t ω • scoreVector π θ (ω t)) ∂ν) atTop
      (𝓝 (gradient (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ) θ)) := by
  obtain ⟨_,_,_,h⟩ := finite_weight_mean P (π θ) μ r γ hr hγ hlt (scoreVector π θ)
  rw [(theorem_9_4_path P μ γ hγ hlt r hr π θ hd).gradient]
  exact h

end BanditRLProof.PolicyGradient
