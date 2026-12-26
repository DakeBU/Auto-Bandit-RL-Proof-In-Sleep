import BanditRLProof.RL.DiscountedResidualEvent

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–114.
Use geometric decay on a fixed event to identify the conditional action value in the proof of Theorem 9.4 and Lemma 9.5. The gradient calculation is separate.
-/

open MeasureTheory ProbabilityTheory Preorder Filter
open MeasureTheory.Filtration
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem prefix_pay {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (K : Kernel X X) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → ℝ) (γ : ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (t : ℕ)
    (D : Set (ℕ → X)) (hD : MeasurableSet[piLE (X := fun _ : ℕ => X) t] D) :
    (∫ ω in D, futurePay r γ t ω ∂paths K μ) =
      ∫ ω in D, fromPoint K r γ (ω t) ∂paths K μ := by
  let ν := paths K μ
  let q := fromPoint K r γ
  let e := fun n => ∫ ω in D, futurePay r γ n ω - q (ω n) ∂ν
  let C := (1 - γ)⁻¹
  have b : ∀ n, ‖e n‖ ≤ C * ν.real D := by
    intro n
    apply norm_setIntegral_le_of_norm_le_const (measure_lt_top ν D)
    intro ω _
    have hf := (future_control r γ (measurable_of_countable r) hr hγ hlt ν n).2.1 ω
    have hv := point_bounds K hr hγ hlt (ω n)
    rw [Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr
      ⟨(sub_le_self _ hv.1).trans hf.2, (sub_le_self _ hf.1).trans hv.2⟩
  have iter (n : ℕ) : e t = γ ^ n * e (t + n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hs : e (t+n) = γ * e (t+n+1) :=
        residual_step K μ r γ hr hγ hlt _ D
          ((piLE (X := fun _ : ℕ => X)).mono (Nat.le_add_right t n) _ hD)
      rw [ih, hs, pow_succ, mul_assoc, ← Nat.add_assoc]
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one hγ hlt).mul_const (C * ν.real D)
  rw [zero_mul] at lim
  have hz : ‖e t‖ ≤ 0 := by
    apply ge_of_tendsto lim
    refine Eventually.of_forall fun n => ?_
    rw [iter n, norm_mul, Real.norm_of_nonneg (pow_nonneg hγ n)]
    exact mul_le_mul_of_nonneg_left (b _) (pow_nonneg hγ n)
  have iq : Integrable (fun ω : ℕ → X => q (ω t)) ν := by
    apply Integrable.of_bound ((measurable_of_countable q).comp
      (measurable_pi_apply _)).aestronglyMeasurable C
    filter_upwards with ω
    change ‖fromPoint K r γ (ω t)‖ ≤ (1 - γ)⁻¹
    rw [Real.norm_of_nonneg (point_bounds K hr hγ hlt _).1]
    exact (point_bounds K hr hγ hlt _).2
  have ig := (future_control r γ (measurable_of_countable r) hr hγ hlt ν t).2.2
  have he := norm_le_zero_iff.mp hz
  unfold e at he
  rw [integral_sub ig.integrableOn iq.integrableOn] at he
  exact sub_eq_zero.mp he

theorem conditional_pay {X : Type*} [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    (K : Kernel X X) [IsMarkovKernel K] (μ : Measure X) [IsProbabilityMeasure μ]
    (r : X → ℝ) (γ : ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (t : ℕ) (m : MeasurableSpace (ℕ → X))
    (hm : m ≤ piLE (X := fun _ : ℕ => X) t)
    (hx : Measurable[m] (fun ω : ℕ → X => ω t)) :
    (paths K μ)[futurePay r γ t | m] =ᵐ[paths K μ] fun ω => fromPoint K r γ (ω t) := by
  have hle := hm.trans ((piLE (X := fun _ : ℕ => X)).le t)
  have hq := (measurable_of_countable (fromPoint K r γ)).comp hx
  have hi : Integrable (fun ω : ℕ → X => fromPoint K r γ (ω t)) (paths K μ) := by
    apply Integrable.of_bound (hq.stronglyMeasurable.mono hle).aestronglyMeasurable ((1 - γ)⁻¹)
    filter_upwards with ω
    change ‖fromPoint K r γ (ω t)‖ ≤ (1 - γ)⁻¹
    rw [Real.norm_of_nonneg (point_bounds K hr hγ hlt _).1]
    exact (point_bounds K hr hγ hlt _).2
  exact (ae_eq_condExp_of_forall_setIntegral_eq hle
    (future_control r γ (measurable_of_countable r) hr hγ hlt (paths K μ) t).2.2
    (fun _ _ _ => hi.integrableOn)
    (fun D hd _ => (prefix_pay K μ r γ hr hγ hlt t D (hm D hd)).symm)
    hq.aestronglyMeasurable).symm

theorem conditional_action_value {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (r : S × A → ℝ) (γ : ℝ)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (t : ℕ) :
    let ν := paths (transition P π) (choose π ∘ₘ μ)
    let m := MeasurableSpace.comap (fun ω : ℕ → S × A => ω t) inferInstance
    ν[futurePay r γ t | m] =ᵐ[ν] fun ω => actionValue P π r γ (ω t) := by
  let m := MeasurableSpace.comap (fun ω : ℕ → S × A => ω t) inferInstance
  have hm : m ≤ piLE (X := fun _ : ℕ => S × A) t := by
    rw [piLE_eq_comap_frestrictLe]
    rintro _ ⟨U, hu, rfl⟩
    let last : ((i : Finset.Iic t) → S × A) → S × A :=
      fun h => h ⟨t, Finset.mem_Iic.mpr le_rfl⟩
    have ml : Measurable last := measurable_pi_apply _
    exact ⟨last ⁻¹' U, ml hu, rfl⟩
  exact conditional_pay (transition P π) (choose π ∘ₘ μ) r γ hr hγ hlt t m hm
    (measurable_iff_comap_le.mpr le_rfl)

end BanditRLProof.PolicyGradient
