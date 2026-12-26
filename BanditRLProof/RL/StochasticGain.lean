import BanditRLProof.RL.SmoothMoments

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 116–117.
Condition the stochastic ascent inequality on the current point. Combine the conditional first and second moments and then integrate. The positive step restriction first enters when comparing the coefficient with half the step.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem stochastic_gain {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    {η σ : ℝ}
    (X G Y : Ω → E) (hx : Measurable X) (hy : Measurable Y) (hm : MemLp X 2 μ)
    (hg : Measurable G) (hu : Y =ᵐ[μ] fun w => X w + η • G w)
    (hc : μ[G | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun w => gradient J (X w))
    (hn : noiseBound μ (MeasurableSpace.comap X inferInstance)
      (fun w => G w - gradient J (X w)) σ) :
    MemLp Y 2 μ ∧
      ((fun w => J (X w) + (η - β * η^2 / 2) * ‖gradient J (X w)‖^2 -
        β * η^2 / 2 * σ^2) ≤ᵐ[μ]
        μ[(fun w => J (Y w)) | MeasurableSpace.comap X inferInstance]) := by
  let mΩ : MeasurableSpace Ω := inferInstance
  let m := MeasurableSpace.comap X inferInstance
  letI : MeasurableSpace Ω := mΩ
  have hsub : m ≤ mΩ := measurable_iff_comap_le.mp hx
  let v := fun w => gradient J (X w)
  obtain ⟨hv,hv2⟩ := gradient_second μ hb hs X hx hm
  obtain ⟨hg2,ha,hbnd⟩ := conditional_oracle μ m hsub v G hv hv2
    hg.aestronglyMeasurable σ hn hc
  have hy2 : MemLp Y 2 μ := (memLp_congr_ae hu).mpr (hm.add (hg2.const_smul η))
  refine ⟨hy2,?_⟩
  let A := fun w => J (X w)
  let B := fun w => inner ℝ (v w) (G w)
  let C := fun w => ‖G w‖^2
  let k := β * η^2 / 2
  have hA : Integrable A μ := smooth_integrable μ hb hs X hx hm
  have hB : Integrable B μ :=
    (hv2.norm.integrable_mul hg2.norm).mono' (hv2.1.inner hg2.1)
      (Eventually.of_forall fun _ => norm_inner_le_norm _ _)
  have hC : Integrable C μ := (memLp_two_iff_integrable_sq_norm hg2.1).mp hg2
  have hY := smooth_integrable μ hb hs Y hy hy2
  have hAm : StronglyMeasurable[m] A :=
    (hs.1.continuous.measurable.comp (show Measurable[m] X from
      Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hl : (A + η • B - k • C) ≤ᵐ[μ] fun w => J (Y w) := by
    filter_upwards [hu] with w hw
    rw [hw]
    exact direction_lower hb.le hs (X w) (G w) η
  have hle := condExp_mono (m := m) ((hA.add (hB.smul η)).sub (hC.smul k)) hY hl
  filter_upwards [hle,condExp_sub (hA.add (hB.smul η)) (hC.smul k) m,
    condExp_add hA (hB.smul η) m,condExp_smul (μ := μ) η B m,condExp_smul (μ := μ) k C m,
    ha,hbnd] with w hw h₁ h₂ h₃ h₄ h₅ h₆
  change μ[B | m] w = ‖v w‖^2 at h₅
  change μ[C | m] w ≤ ‖v w‖^2 + σ^2 at h₆
  apply le_trans _ hw
  rw [h₁,Pi.sub_apply,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul,condExp_of_stronglyMeasurable hsub hAm hA,h₅]
  change A w + (η - k) * ‖v w‖^2 - k * σ^2 ≤ _
  have hk : 0 ≤ k := by unfold k; positivity
  linarith only [mul_le_mul_of_nonneg_left h₆ hk]

theorem expected_ascent {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    {η σ : ℝ} (he : 0 < η) (hl : η ≤ 1 / β)
    (X G Y : Ω → E) (hx : Measurable X) (hy : Measurable Y) (hm : MemLp X 2 μ)
    (hg : Measurable G) (hu : Y =ᵐ[μ] fun w => X w + η • G w)
    (hc : μ[G | MeasurableSpace.comap X inferInstance] =ᵐ[μ] fun w => gradient J (X w))
    (hn : noiseBound μ (MeasurableSpace.comap X inferInstance)
      (fun w => G w - gradient J (X w)) σ) :
    MemLp Y 2 μ ∧
      η / 2 * (∫ w, ‖gradient J (X w)‖^2 ∂μ) ≤
        (∫ w, J (Y w) ∂μ) - (∫ w, J (X w) ∂μ) + β * η^2 / 2 * σ^2 := by
  obtain ⟨hy2,hw⟩ := stochastic_gain μ hb hs X G Y hx hy hm hg hu hc hn
  refine ⟨hy2,?_⟩
  have hi := smooth_integrable μ hb hs X hx hm
  have hv := (gradient_second μ hb hs X hx hm).2
  have hq := (memLp_two_iff_integrable_sq_norm hv.1).mp hv
  have hbq := hq.const_mul (η - β * η^2 / 2)
  have hk : Integrable (fun _ : Ω => β * η^2 / 2 * σ^2) μ := integrable_const _
  have h := integral_mono_ae ((hi.add hbq).sub hk) integrable_condExp hw
  simp only [Pi.sub_apply,Pi.add_apply] at h
  rw [integral_sub (show Integrable (fun w => J (X w) +
    (η - β * η^2 / 2) * ‖gradient J (X w)‖^2) μ from hi.add hbq) hk,
    integral_add hi hbq,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_condExp (measurable_iff_comap_le.mp hx)] at h
  have hη : η / 2 ≤ η - β * η^2 / 2 := by
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mp hl) he.le]
  have hpos : 0 ≤ ∫ w, ‖gradient J (X w)‖^2 ∂μ :=
    integral_nonneg (fun _ => sq_nonneg _)
  linarith only [h,mul_le_mul_of_nonneg_right hη hpos]

end BanditRLProof.PolicyGradient
