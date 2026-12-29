import BanditRLProof.OFULSelfNormalizedMarkov
import BanditRLProof.ConditionalExpectationReward
import BanditRLProof.ConcentrationSubGaussian

/-!
Agarwal et al., June 27, 2026. The conditional Hoeffding step of Lemma A.16, p. 195. Apply the bounded
centered estimate inside the conditional probability kernel.
-/

open MeasureTheory ProbabilityTheory Set BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.UniformNoise

theorem conditional_proxy :
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (i : ℕ) (X : Ω → ℝ) (H : ℝ), 0 < H → StronglyMeasurable[F (i+1)] X →
    (μ[X | F i] =ᵐ[μ] 0) → (∀ᵐ w ∂μ, |X w| ≤ H) →
    HasCondSubgaussianMGF (F i) (F.le i) X (constantSquaredVarianceProxy H i) μ := by
  intro Ω m std μ prob F i X H hH hi h0 hb
  have hm := (hi.mono (F.le _)).measurable
  have hint : Integrable X μ :=
    Integrable.of_bound hm.aestronglyMeasurable H (by simpa [Real.norm_eq_abs] using hb)
  have htrim := ae_eq_trim_of_measurable (F.le i) stronglyMeasurable_condExp.measurable
    measurable_const h0
  have hz := (condExp_ae_eq_trim_integral_condExpKernel (F.le i) hint).symm.trans htrim
  have ha : ∀ᵐ w ∂μ.trim (F.le i), ∀ᵐ v ∂(condExpKernel μ (F i)) w, X v ∈ Icc (-H) H := by
    apply Measure.ae_ae_of_ae_comp
    rw [condExpKernel_comp_trim]
    exact hb.mono fun _ h => abs_le.mp h
  have hc : Concentration.intervalVarianceProxy (-H) H = constantSquaredVarianceProxy H i := by
    apply NNReal.eq
    simp only [Concentration.intervalVarianceProxy,NNReal.coe_pow,NNReal.coe_div,
      coe_nnnorm,Real.norm_eq_abs,constantSquaredVarianceProxy,NNReal.coe_ofNat]
    rw [abs_of_pos (by linarith : 0 < H - -H)]
    change _ = H^2
    ring
  refine ConditionalExpectationReward.hasCondSubgaussianMGF_of_condExpKernel_map_eq
    μ (F i) (F.le i) X _ hm (fun w => ((condExpKernel μ (F i)) w).map X)
    (Filter.Eventually.of_forall fun _ => rfl) ?_
  filter_upwards [hz,ha] with w hw h
  apply (HasSubgaussianMGF.id_map_iff hm.aemeasurable).mpr
  change (∫ v, X v ∂(condExpKernel μ (F i)) w) = 0 at hw
  have hh := Concentration.boundedCentered_hasSubgaussianMGF_of_mem_Icc_integral_eq
    _ hm.aemeasurable h hw
  simpa only [sub_zero,hc] using hh

end BanditRLProof.RL.UniformNoise
