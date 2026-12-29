import BanditRLProof.RL.GradientScore

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Theorem 9.4, occupation and advantage forms. The finite pair table is normalized, so the return gradient carries the reciprocal of one minus the discount.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem finite_riesz {X Θ : Type*} [Fintype X] [NormedAddCommGroup Θ]
    [InnerProductSpace ℝ Θ] [CompleteSpace Θ] (c : ℝ) (d f : X → ℝ) (g : X → Θ) :
    InnerProductSpace.toDual ℝ Θ (c • ∑ x, d x • (f x • g x)) =
      c • ∑ x, d x • (f x • InnerProductSpace.toDual ℝ Θ (g x)) := by
  simp [map_sum]

theorem theorem_9_4_occupation {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) :
    HasGradientAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ)
      ((1-γ)⁻¹ • ∑ x, planMass P γ μ (π θ) x •
        (actionValue P (π θ) r γ x • scoreVector π θ x)) θ := by
  have h := score_occupation_derivative P μ γ hγ hlt r hr π θ
    (fun x => fderiv ℝ (fun u => (π u x.1).real {x.2}) θ) (fun x => (hd x).hasFDerivAt)
  rw [hasGradientAt_iff_hasFDerivAt, finite_riesz]
  simpa [scoreVector] using h

theorem theorem_9_4_advantage {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [CompleteSpace Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (hd : ∀ x : S × A, DifferentiableAt ℝ (fun u => (π u x.1).real {x.2}) θ) :
    HasGradientAt (fun u => expected (transition P (π u)) (choose (π u) ∘ₘ μ) r γ)
      ((1-γ)⁻¹ • ∑ x, planMass P γ μ (π θ) x •
        (advantage P r γ (π θ) x • scoreVector π θ x)) θ := by
  have h := theorem_9_4_occupation P μ γ hγ hlt r hr π θ hd
  rw [advantage_shift P (π θ) μ γ hγ hlt r (scoreVector π θ)
    (vector_center π θ hd)] at h
  exact h

end BanditRLProof.PolicyGradient
