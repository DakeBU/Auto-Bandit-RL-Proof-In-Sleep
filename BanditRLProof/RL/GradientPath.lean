import BanditRLProof.RL.GradientOccupation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Theorem 9.4, discounted action-value path. The trajectory objective includes a policy-dependent initial action. Both weighted series in the estimation step are integrable.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem gradient_means {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    let U := fun ω : ℕ → S × A => ∑' t : ℕ, γ^t •
      (futurePay r γ t ω • scoreVector π θ (ω t))
    let V := fun ω : ℕ → S × A => ∑' t : ℕ, γ^t •
      (actionValue P (π θ) r γ (ω t) • scoreVector π θ (ω t))
    Integrable U ν ∧ Integrable V ν ∧ (∫ ω, U ω ∂ν) = (∫ ω, V ω ∂ν) := by
  obtain ⟨hu,hv,h,_⟩ := finite_weight_mean P (π θ) μ r γ hr hγ hlt (scoreVector π θ)
  exact ⟨hu,hv,h⟩

theorem theorem_9_4_path {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) :
    let ν := paths (transition P (π θ)) (choose (π θ) ∘ₘ μ)
    let V := fun ω : ℕ → S × A => ∑' t : ℕ, γ^t •
      (actionValue P (π θ) r γ (ω t) • scoreVector π θ (ω t))
    HasGradientAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ) (∫ ω, V ω ∂ν) θ := by
  dsimp only
  rw [vector_occupation P (π θ) μ γ hγ hlt
    (fun x => actionValue P (π θ) r γ x • scoreVector π θ x)]
  exact theorem_9_4_occupation P μ γ hγ hlt r hr π θ hd

end BanditRLProof.PolicyGradient
