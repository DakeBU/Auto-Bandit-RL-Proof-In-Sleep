import BanditRLProof.RL.VectorOccupation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Theorem 9.4, changes of representation. State values cancel for row-centered vector weights. These equalities compare expectations before identifying an objective derivative.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem advantage_shift {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (r : S × A → ℝ) (w : S × A → E)
    (hc : ∀ s, ∑ a, (π s).real {a} • w (s,a) = 0) :
    (∑ x, planMass P γ μ π x • (actionValue P π r γ x • w x)) =
      ∑ x, planMass P γ μ π x • (advantage P r γ π x • w x) := by
  let d := planMass P γ μ π
  let b := stateValue P π r γ
  have zero : ∑ x : S × A, d x • (b x.1 • w x) = 0 := by
    rw [Fintype.sum_prod_type]
    apply sum_eq_zero
    intro s _
    have e (a) : d (s,a) • (b s • w (s,a)) =
        (visits d s * b s) • ((π s).real {a} • w (s,a)) := by
      unfold d
      rw [discounted_factor P π μ γ hγ hlt, smul_smul, smul_smul]
      congr 1
      ring
    simp only [e, ← Finset.smul_sum, hc s, smul_zero]
  simp only [advantage, sub_smul, smul_sub, sum_sub_distrib]
  rw [show (∑ x : S × A, planMass P γ μ π x • (stateValue P π r γ x.1 • w x)) = 0 from zero,
    sub_zero]

theorem centered_means {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (r : S × A → ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (w : S × A → E)
    (hc : ∀ s, ∑ a, (π s).real {a} • w (s,a) = 0) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    let U := fun ω => ∑' t : ℕ, γ^t • (futurePay r γ t ω • w (ω t))
    let V := fun ω => ∑' t : ℕ, γ^t • (actionValue P π r γ (ω t) • w (ω t))
    let D := planMass P γ μ π
    (∫ ω, U ω ∂ν) = (∫ ω, V ω ∂ν) ∧
      (∫ ω, V ω ∂ν) = (1-γ)⁻¹ • (∑ x, D x • (actionValue P π r γ x • w x)) ∧
      (∫ ω, V ω ∂ν) = (1-γ)⁻¹ • (∑ x, D x • (advantage P r γ π x • w x)) := by
  intro ν U V D
  have h := vector_occupation P π μ γ hγ hlt (fun x => actionValue P π r γ x • w x)
  refine ⟨(finite_weight_mean P π μ r γ hr hγ hlt w).2.2.1, h, ?_⟩
  rw [← advantage_shift P π μ γ hγ hlt r w hc]
  exact h

end BanditRLProof.PolicyGradient
