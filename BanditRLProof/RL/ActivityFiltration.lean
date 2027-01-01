import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-!
Agarwal et al., June 27, 2026. Lemma A.7 on p. 190. A four-point model with a past that
reveals the squared step, leaving its conditional mean equal to zero.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

/-- The uniform probability measure on four outcomes. -/
def fourLaw : Measure (Fin 4) :=
  (PMF.uniformOfFintype (Fin 4)).toMeasure

/-- A positive and a negative unit step and two inactive outcomes. -/
def fourStep (w : Fin 4) : ℝ :=
  if w = 0 then 1 else if w = 1 then -1 else 0

/-- The squared increment revealed before its sign is known. -/
def fourInfo (w : Fin 4) : ℝ := (fourStep w)^2

theorem four_integral (f : Fin 4 → ℝ) :
    (∫ w, f w ∂fourLaw) = (f 0+f 1+f 2+f 3)/4 := by
  letI : IsProbabilityMeasure fourLaw := by unfold fourLaw;infer_instance
  rw [integral_fintype Integrable.of_finite,Fin.sum_univ_four]
  have hp (i : Fin 4) : fourLaw.real {i} = 1/4 := by
    unfold Measure.real fourLaw
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply,Fintype.card_fin]
    norm_num
  simp only [hp,smul_eq_mul]
  ring

theorem four_conditioning :
  IsProbabilityMeasure fourLaw ∧ Integrable fourStep fourLaw ∧
    (∀ w, |fourStep w| ≤ 1) ∧
    fourLaw[fourStep | MeasurableSpace.comap fourInfo inferInstance] =ᵐ[fourLaw] (fun _ => 0) ∧
    fourLaw[fun w => (fourStep w)^2 | MeasurableSpace.comap fourInfo inferInstance] =ᵐ[fourLaw] (fun w => (fourStep w)^2) := by
  letI : IsProbabilityMeasure fourLaw := by unfold fourLaw;infer_instance
  have hG : MeasurableSpace.comap fourInfo inferInstance ≤ (inferInstanceAs (MeasurableSpace (Fin 4))) :=
    measurable_iff_comap_le.mp (measurable_of_finite fourInfo)
  have hX : Integrable fourStep fourLaw := Integrable.of_finite
  refine ⟨inferInstance,hX,?_,?_,?_⟩
  · intro w
    unfold fourStep
    split_ifs <;> norm_num
  · symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hG hX
      (fun _ _ _ => (integrable_const (0:ℝ)).integrableOn) ?_
      stronglyMeasurable_const.aestronglyMeasurable
    intro s hs _
    have hsm := hG s hs
    rw [integral_zero,← integral_indicator hsm,four_integral]
    have same : (0:Fin 4) ∈ s ↔ (1:Fin 4) ∈ s := by
      obtain ⟨t,_,rfl⟩ := hs
      simp only [mem_preimage]
      rw [show fourInfo 0 = fourInfo 1 by norm_num [fourInfo,fourStep]]
    by_cases h : (1:Fin 4) ∈ s <;> norm_num [Set.indicator,same,h,fourStep,
      show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
      show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide]
  · have hm : Measurable[MeasurableSpace.comap fourInfo inferInstance] fourInfo := measurable_iff_comap_le.mpr le_rfl
    exact Filter.EventuallyEq.of_eq (condExp_of_stronglyMeasurable hG hm.stronglyMeasurable
      (Integrable.of_finite (μ := fourLaw)))

end BanditRLProof.RL.ScalarConcentration
