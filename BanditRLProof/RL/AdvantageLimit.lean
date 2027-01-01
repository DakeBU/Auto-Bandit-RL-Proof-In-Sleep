import BanditRLProof.RL.PolicyImprovement

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 5–6, 19, 121.
Use bounded monotone values and fixed transition probabilities to derive advantage limits.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem state_limit {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : ℕ → Kernel S A) [∀ t, IsMarkovKernel (π t)]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hm : ∀ s, Monotone (fun t => stateValue P (π t) r γ s)) :
    ∃ v : S → ℝ, ∀ s, Tendsto (fun t => stateValue P (π t) r γ s) atTop (𝓝 (v s)) := by
  refine ⟨fun s => ⨆ t, stateValue P (π t) r γ s, fun s => ?_⟩
  apply tendsto_atTop_ciSup (hm s)
  refine ⟨(1-γ)⁻¹, ?_⟩
  rintro _ ⟨t,rfl⟩
  exact (state_interval P (π t) γ hγ hlt r hr s).2

theorem advantage_limit {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : ℕ → Kernel S A) [∀ t, IsMarkovKernel (π t)]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (v : S → ℝ) (hv : ∀ s, Tendsto (fun t => stateValue P (π t) r γ s) atTop (𝓝 (v s))) (x : S × A) :
    Tendsto (fun t => advantage P r γ (π t) x) atTop
      (𝓝 (r x + γ * (∫ s, v s ∂P x) - v x.1)) := by
  have hi : Tendsto (fun t => ∫ s, stateValue P (π t) r γ s ∂P x) atTop (𝓝 (∫ s, v s ∂P x)) := by
    have he (u : S → ℝ) : (∫ s, u s ∂P x) = ∑ s, (P x).real {s} * u s := by
      rw [integral_fintype (table_integrable _ _)]
      simp only [smul_eq_mul]
    simp_rw [he]
    exact tendsto_finset_sum univ fun s _ => tendsto_const_nhds.mul (hv s)
  have hq (t : ℕ) := (stationary_consistency P (π t) hr hγ hlt).2 x
  simp_rw [advantage, hq]
  exact (tendsto_const_nhds.add (tendsto_const_nhds.mul hi)).sub (hv x.1)

end BanditRLProof.PolicyGradient
