import BanditRLProof.RL.OuterRemainder

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Lemma 9.5 through the action-value expression. Replacing complete future returns by action values preserves the mean. The gradient identification in Theorem 9.4 is separate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem monte_carlo_mean {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (r : S × A → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (w : S × A → E) (M : ℝ) (hM : 0 ≤ M) (hw : ∀ x, ‖w x‖ ≤ M) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    let G := fun t (ω : ℕ → S × A) => futurePay r γ t ω • w (ω t)
    let L := fun t (ω : ℕ → S × A) => actionValue P π r γ (ω t) • w (ω t)
    let U := fun ω => ∑' t, γ ^ t • G t ω
    let V := fun ω => ∑' t, γ ^ t • L t ω
    Integrable U ν ∧ Integrable V ν ∧
      (∫ ω, U ω ∂ν) = (∫ ω, V ω ∂ν) ∧
      ∀ T : ℕ, ‖(∫ ω, V ω ∂ν) - ∫ ω, ∑ t ∈ range T, γ ^ t • G t ω ∂ν‖ ≤
        γ ^ T * M / (1 - γ) ^ 2 := by
  intro ν G L U V
  have single (t : ℕ) := weighted_return P π μ r γ hr hγ hlt w M hw t
  let B := (1-γ)⁻¹ * M
  have hC : 0 ≤ (1-γ)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hlt.le)
  have hB : 0 ≤ B := mul_nonneg hC hM
  have bg (t : ℕ) (ω : ℕ → S × A) : ‖G t ω‖ ≤ B := by
    have bd := (future_control r γ (measurable_of_countable r) hr hγ hlt ν t).2.1 ω
    dsimp only [G]
    rw [norm_smul, Real.norm_of_nonneg bd.1]
    exact mul_le_mul bd.2 (hw _) (norm_nonneg _) hC
  have bl (t : ℕ) (ω : ℕ → S × A) : ‖L t ω‖ ≤ B := by
    have bd := actionValue_bounds P π hr hγ hlt (ω t)
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg bd.1]
    exact mul_le_mul bd.2 (hw _) (norm_nonneg _) hC
  obtain ⟨iu,hu,tail⟩ := discounted_mean ν γ B hγ hlt hB G (fun t => (single t).1) bg
  obtain ⟨iv,hv,_⟩ := discounted_mean ν γ B hγ hlt hB L (fun t => (single t).2.1) bl
  have eq : (∫ ω, U ω ∂ν) = ∫ ω, V ω ∂ν :=
    hu.unique (hv.congr_fun (fun t => congrArg (fun z : E => γ^t • z) (single t).2.2))
  refine ⟨iu, iv, eq, fun T => ?_⟩
  rw [← eq, show γ ^ T * M / (1-γ)^2 = γ ^ T * B / (1-γ) by
    unfold B
    rw [div_eq_mul_inv, div_eq_mul_inv, ← inv_pow]
    ring]
  exact tail T

theorem finite_weight_mean {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (r : S × A → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (w : S × A → E) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    let G := fun t (ω : ℕ → S × A) => futurePay r γ t ω • w (ω t)
    let L := fun t (ω : ℕ → S × A) => actionValue P π r γ (ω t) • w (ω t)
    let U := fun ω => ∑' t, γ ^ t • G t ω
    let V := fun ω => ∑' t, γ ^ t • L t ω
    Integrable U ν ∧ Integrable V ν ∧
      (∫ ω, U ω ∂ν) = (∫ ω, V ω ∂ν) ∧
      Tendsto (fun T : ℕ => ∫ ω, ∑ t ∈ range T, γ ^ t • G t ω ∂ν) atTop
        (𝓝 (∫ ω, V ω ∂ν)) := by
  intro ν G L U V
  let M := ∑ x : S × A, ‖w x‖
  have hM : 0 ≤ M := sum_nonneg fun _ _ => norm_nonneg _
  have hw (x) : ‖w x‖ ≤ M := single_le_sum (f := fun y => ‖w y‖)
    (fun y _ => norm_nonneg _) (mem_univ x)
  obtain ⟨iu,iv,he,ht⟩ := monte_carlo_mean P π μ r γ hr hγ hlt w M hM hw
  refine ⟨iu,iv,he,?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one hγ hlt).mul_const M).div_const
    ((1 - γ) ^ 2)
  rw [zero_mul, zero_div] at hlim
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
  rw [norm_sub_rev]
  exact ht n

end BanditRLProof.PolicyGradient
