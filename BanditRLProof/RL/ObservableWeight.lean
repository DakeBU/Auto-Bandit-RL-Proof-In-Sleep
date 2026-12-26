import BanditRLProof.RL.ConditionalReturn
import BanditRLProof.RL.BoundedBaseline
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
An observable weight can leave a conditional expectation under explicit integrability hypotheses. Apply this to a bounded vector function of the current pair.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem observed_weight {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ν : Measure Ω) [IsProbabilityMeasure ν] (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (Y Z : Ω → ℝ) (s : Ω → E) (hi : Integrable Y ν)
    (hs : StronglyMeasurable[m] s) (hp : Integrable (fun ω => Y ω • s ω) ν)
    (hz : ν[Y | m] =ᵐ[ν] Z) :
    Integrable (fun ω => Z ω • s ω) ν ∧
      (∫ ω, Y ω • s ω ∂ν) = ∫ ω, Z ω • s ω ∂ν := by
  have h : ν[Y • s | m] =ᵐ[ν] fun ω => Z ω • s ω := by
    refine (condExp_smul_of_aestronglyMeasurable_right hi hp hs.aestronglyMeasurable).trans ?_
    filter_upwards [hz] with ω he
    exact congrArg (fun a : ℝ => a • s ω) he
  refine ⟨integrable_condExp.congr h, ?_⟩
  exact (integral_condExp hm (f := Y • s) (μ := ν)).symm.trans (integral_congr_ae h)

theorem weighted_return {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (r : S × A → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (w : S × A → E) (M : ℝ) (hw : ∀ x, ‖w x‖ ≤ M) (t : ℕ) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    let G := fun t (ω : ℕ → S × A) => futurePay r γ t ω • w (ω t)
    let L := fun t (ω : ℕ → S × A) => actionValue P π r γ (ω t) • w (ω t)
    Integrable (G t) ν ∧ Integrable (L t) ν ∧
      (∫ ω, G t ω ∂ν) = ∫ ω, L t ω ∂ν := by
  intro ν G L
  let m := MeasurableSpace.comap (fun ω : ℕ → S × A => ω t) inferInstance
  have hm : m ≤ MeasurableSpace.pi := (measurable_pi_apply t).comap_le
  have mw : StronglyMeasurable w := StronglyMeasurable.of_discrete
  have hs : StronglyMeasurable[m] (fun ω : ℕ → S × A => w (ω t)) :=
    mw.comp_measurable (measurable_iff_comap_le.mpr le_rfl)
  obtain ⟨mg,bg,ig⟩ := future_control r γ (measurable_of_countable r) hr hγ hlt ν t
  have hi : Integrable (G t) ν := by
    apply Integrable.of_bound (mg.stronglyMeasurable.smul
      (hs.mono hm)).aestronglyMeasurable ((1 - γ)⁻¹ * M)
    filter_upwards with ω
    rw [norm_smul, Real.norm_of_nonneg (bg ω).1]
    exact mul_le_mul (bg ω).2 (hw _) (norm_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hlt.le))
  exact ⟨hi, observed_weight (mΩ := MeasurableSpace.pi) ν m hm (futurePay r γ t)
    (fun ω => actionValue P π r γ (ω t)) _ ig hs hi
    (conditional_action_value P π μ r γ hr hγ hlt t)⟩

end BanditRLProof.PolicyGradient
