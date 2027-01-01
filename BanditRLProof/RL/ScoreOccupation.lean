import BanditRLProof.RL.ScoreCentering

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Use the policy factorization of pair occupation and the entry derivative to obtain the action-value occupation formula in the continuous dual.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem change_to_pair {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {Θ : Type*} [NormedAddCommGroup Θ] [NormedSpace ℝ Θ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ)
    (π : Θ → Kernel S A) [∀ u, IsMarkovKernel (π u)] (θ : Θ)
    (D : S × A → Θ →L[ℝ] ℝ)
    (hd : ∀ x, HasFDerivAt (fun u => (π u x.1).real {x.2}) (D x) θ) (x : S × A) :
    (visits (planMass P γ μ (π θ)) x.1 * actionValue P (π θ) r γ x) • D x =
      planMass P γ μ (π θ) x • (actionValue P (π θ) r γ x • supportedScore π θ x) := by
  obtain ⟨s,a⟩ := x
  rw [discounted_factor P (π θ) μ γ hγ hlt s a,
    ← score_recovers_entry π θ (s,a) _ (hd (s,a)), ← mul_smul, ← mul_smul]
  rw [mul_right_comm]

theorem score_occupation_derivative {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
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
        (actionValue P (π θ) r γ x • supportedScore π θ x)) θ := by
  have h := trajectory_derivative P μ γ hγ hlt r hr π θ D hd
  simp_rw [change_to_pair P μ γ hγ hlt r π θ D hd] at h
  exact h

end BanditRLProof.PolicyGradient
