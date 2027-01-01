import BanditRLProof.RL.VanishingIncrement

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–113.
Fréchet derivative of the finite stationary policy objective in terms of entry derivatives. Include the initial action law. This direct calculation avoids an infinite log-likelihood series.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem policy_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) :
    HasFDerivAt (fun u => primalCost μ (stateValue P (π u) r γ))
      ((1-γ)⁻¹ • ∑ x : S × A,
        (visits (planMass P γ μ (π θ)) x.1 * actionValue P (π θ) r γ x) • D x) θ := by
  let J := fun u => primalCost μ (stateValue P (π u) r γ)
  have h := HasFDerivAt.fun_sum (u := univ) fun x _ =>
    weighted_increment P μ γ hγ hlt r hr π θ D hd x
  have e : J = fun u => (1-γ)⁻¹ * (∑ x : S × A, visits (planMass P γ μ (π u)) x.1 *
      (((π u x.1).real {x.2} - (π θ x.1).real {x.2}) * actionValue P (π θ) r γ x)) + J θ := by
    funext u
    have hdiff := policy_increment P (π θ) μ γ hγ hlt r hr (π u)
    rw [div_eq_inv_mul] at hdiff
    exact sub_eq_iff_eq_add.mp hdiff
  rw [← show J = (fun u => primalCost μ (stateValue P (π u) r γ)) from rfl, e]
  exact (h.const_mul ((1-γ)⁻¹)).add_const (J θ)

theorem trajectory_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) :
    HasFDerivAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ)
      ((1-γ)⁻¹ • ∑ x : S × A,
        (visits (planMass P γ μ (π θ)) x.1 * actionValue P (π θ) r γ x) • D x) θ := by
  simp_rw [fun u => initial_objective P (π u) μ γ hγ hlt r hr]
  exact policy_derivative P μ γ hγ hlt r hr π θ D hd

end BanditRLProof.PolicyGradient
