import BanditRLProof.OnlineValidationSections

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
Integrate validation sections over the training probability. Candidate dependence through training is unrestricted. The fresh validation observations have product law independent of training.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem event_from_slices {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q]
    (E : Set (Ω × Y)) (hm : MeasurableSet E) (b : ℝ)
    (h : ∀ ω, b ≤ Q.real {z | (ω,z) ∈ E}) :
    b ≤ (P.prod Q).real E := by
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top (P.prod Q) E)).mp
  rw [Measure.prod_apply hm]
  calc
    ENNReal.ofReal b = ∫⁻ _ : Ω, ENNReal.ofReal b ∂P := by simp
    _ ≤ _ := lintegral_mono fun ω =>
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top Q _)).mpr (h ω)

theorem independent_validation {Ω I D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace V] [Fintype I] [Nonempty I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0:ℝ) 1)
    (X : I → Ω → V) (hx : ∀ i, Measurable (X i)) (T : ℕ)
    (ht : 0 < T) (δ : ℝ) (hd : 0 < δ) (hlt : δ < 1) :
    let E := validationSuccess ρ f X T (2 * Real.sqrt (2 * Real.log (2 * Fintype.card I / δ) / T))
    MeasurableSet E ∧ 1 - δ ≤ (P.prod (Measure.pi (fun _ : Fin T => ρ))).real E := by
  have hm := measurable_validation_success ρ f hf X hx T
    (2 * Real.sqrt (2 * Real.log (2 * Fintype.card I / δ) / T))
  refine ⟨hm,event_from_slices P _ _ hm _ ?_⟩
  exact validation_success_slice ρ f (fun x => hf.comp (measurable_const.prodMk measurable_id))
    hb X T ht δ hd hlt

end BanditRL.OnlineRisk
