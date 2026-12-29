import BanditRLProof.RL.UniformNet
import BanditRLProof.ConcentrationSubGaussian
import Mathlib.Probability.Independence.Basic

/-!
Agarwal et al., June 27, 2026. Lemma A.18, p. 197. The exact two-sided bound for a finite nonempty class of
measurable losses on a positive finite independent sample, including a zero envelope.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- Absolute gap between the empirical mean on a finite sample and the population mean. -/
def deviation {Z : Type*} [MeasurableSpace Z] {m : ℕ} (ν : Measure Z)
    (f : Z → ℝ) (D : Fin m → Z) : ℝ :=
  |(∑ i, f (D i)) / (m : ℝ) - ∫ z, f z ∂ν|

theorem sum_scale (m : ℕ) (B p : ℝ) (hm : 0 < m) (hB : 0 < B) (hp : 0 < p)
    (hp' : p ≤ 1) :
    let V := ∑ _ : Fin m, Concentration.intervalVarianceProxy (-B) B
    0 < (V : ℝ) ∧ Concentration.subGaussianSumConfidenceRadius V p =
      B * Real.sqrt (2 * Real.log (2 / p) / m) * m := by
  intro V
  have hv : (V : ℝ) = (m:ℝ) * B^2 := by
    simp only [V,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Concentration.intervalVarianceProxy,NNReal.coe_mul,NNReal.coe_natCast,NNReal.coe_pow,
      NNReal.coe_div,coe_nnnorm,Real.norm_eq_abs,NNReal.coe_ofNat]
    rw [abs_of_pos (by linarith : 0 < B - -B)]
    ring
  have hpos : 0 < (V : ℝ) := hv.symm ▸ (by positivity : 0 < (m:ℝ) * B^2)
  refine ⟨hpos,?_⟩
  have hlog := Real.log_nonneg (show 1 ≤ 2/p from (one_le_div hp).mpr (by linarith))
  apply (sq_eq_sq₀ (Concentration.subGaussianSumConfidenceRadius_nonneg V p)
    (by positivity)).mp
  rw [Concentration.subGaussianSumConfidenceRadius_sq V p hp hp',hv,mul_pow,mul_pow,
    Real.sq_sqrt (by positivity)]
  field_simp

theorem single_loss {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] (m : ℕ) (B p : ℝ) (f : Z → ℝ) (hm : 0 < m)
    (hB : 0 ≤ B) (hp : 0 < p) (hp' : p ≤ 1) (hf : Measurable f) (hb : ∀ z, |f z| ≤ B) :
    Measure.pi (fun _ : Fin m => ν)
      {D | deviation ν f D ≤ B * Real.sqrt (2 * Real.log (2/p) / m)}ᶜ ≤
        ENNReal.ofReal p := by
  rcases hB.eq_or_lt with hB|hB
  · have hf0 : f = 0 := funext fun z => abs_nonpos_iff.mp ((hb z).trans_eq hB.symm)
    subst B
    simp [hf0,deviation]
  let μ := Measure.pi (fun _ : Fin m => ν)
  let a := ∫ z, f z ∂ν
  let X := fun (i : Fin m) (D : Fin m → Z) => f (D i) - a
  let c := fun _ : Fin m => Concentration.intervalVarianceProxy (-B) B
  have hi : iIndepFun X μ := iIndepFun_pi
    (μ := fun _ : Fin m => ν) (X := fun _ z => f z - a)
    (fun _ => (hf.sub measurable_const).aemeasurable)
  have hg (i : Fin m) (_ : i ∈ Finset.univ) : HasSubgaussianMGF (X i) (c i) μ := by
    have h := measurePreserving_eval (fun _ : Fin m => ν) i
    have he : ∫ D, f (D i) ∂μ = a := by
      change ∫ D, f (Function.eval i D) ∂μ = a
      rw [← integral_map h.measurable.aemeasurable hf.aestronglyMeasurable,h.map_eq]
    exact Concentration.boundedCentered_hasSubgaussianMGF_of_mem_Icc_integral_eq
      μ (X := fun D => f (D i)) (hf.comp h.measurable).aemeasurable
      (Filter.Eventually.of_forall fun D => abs_le.mp (hb (D i))) he
  obtain ⟨hv,hr⟩ := sum_scale m B p hm hB hp hp'
  have htail := Concentration.subGaussian_sum_abs_tail_ennreal_delta_of_iIndepFun
    μ hi hg hv p hp hp'
  apply le_trans (measure_mono _) htail
  intro D hd
  change ¬ deviation ν f D ≤ _ at hd
  have he : (∑ i, X i D) = ((∑ i, f (D i)) / (m:ℝ) - a) * m := by
    simp only [X,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,sub_mul,div_mul_cancel₀ _ (by positivity : (m:ℝ) ≠ 0)]
    ring
  change Concentration.subGaussianSumConfidenceRadius (∑ i, c i) p ≤ |∑ i, X i D|
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ (m:ℝ) from Nat.cast_nonneg m),hr]
  exact mul_le_mul_of_nonneg_right (not_le.mp hd).le (Nat.cast_nonneg _)

theorem finite_class :
  ∀ {Z G : Type*} [MeasurableSpace Z] [Fintype G] [Nonempty G]
    (ν : Measure Z) [IsProbabilityMeasure ν] (m : ℕ) (B p : ℝ) (f : G → Z → ℝ),
    0 < m → 0 ≤ B → 0 < p → p < 1 →
    (∀ g, Measurable (f g)) → (∀ g z, |f g z| ≤ B) →
    let μ := Measure.pi (fun _ : Fin m => ν)
    let b := B * Real.sqrt (2 * Real.log (2 * Fintype.card G / p) / m)
    ∃ E : Set (Fin m → Z), MeasurableSet E ∧ ENNReal.ofReal (1-p) ≤ μ E ∧
      ∀ D ∈ E, (⨆ g, deviation ν (f g) D) ≤ b := by
  intro Z G mZ fg ng ν prob m B p f hm hB hp hp' hf hb μ b
  let n : ℝ := Fintype.card G
  have hn : 0 < n := by unfold n; exact_mod_cast Fintype.card_pos
  have hn' : 1 ≤ n := by unfold n; exact_mod_cast Fintype.card_pos
  have he : 2 / (p / n) = 2 * n / p := by field_simp
  let E := fun g => {D : Fin m → Z | deviation ν (f g) D ≤ b}
  have hmeas (g : G) : MeasurableSet (E g) := by
    apply measurableSet_le _ measurable_const
    unfold deviation
    exact (((Finset.measurable_sum Finset.univ fun i _ =>
      (hf g).comp (measurable_pi_apply i)).div_const _).sub measurable_const).abs
  have hfail (g : G) : μ (E g)ᶜ ≤ ENNReal.ofReal (p / Fintype.card G) := by
    have h := single_loss ν m B (p/n) (f g) hm hB (div_pos hp hn)
      ((div_le_one hn).mpr (hp'.le.trans hn')) (hf g) (hb g)
    rw [he] at h
    exact h
  obtain ⟨A,ha,hmass,hgood⟩ := UniformNoise.finite_intersection μ p hp E hmeas hfail
    (fun _ => True) (Filter.Eventually.of_forall fun _ => trivial)
  exact ⟨A,ha,hmass,fun D hD => ciSup_le (fun g => (hgood D hD).2 g)⟩

end BanditRLProof.RL.UniformLoss
