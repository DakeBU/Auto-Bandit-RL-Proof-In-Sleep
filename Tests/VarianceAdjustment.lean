import BanditRLProof.RL.VarianceAdjustment
import BanditRLProof.RL.ActivityFiltration

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.VarianceAdjustmentCanary

theorem signed_adjustment :
    let G := MeasurableSpace.comap fourInfo inferInstance
    let V := fourLaw[fun w => fourStep w ^ 2 | G]
    fourLaw[fun w => Real.exp (1*fourStep w-1^2/(2*(1-1*1/3))*V w) | G] ≤ᵐ[fourLaw]
      (fun _ => 1) := by
  obtain ⟨hp,hi,ha,h0,_⟩ := four_conditioning
  letI : IsProbabilityMeasure fourLaw := hp
  exact (adjusted_step fourLaw (MeasurableSpace.comap fourInfo inferInstance)
    (measurable_iff_comap_le.mp (measurable_of_finite _)) fourStep 1 1
    (measurable_of_finite _) hi (Filter.Eventually.of_forall ha) h0
    one_pos.le one_pos.le (by norm_num)).2

theorem negative_multiplier {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X V : Ω → ℝ) (hx : Measurable X) (hv : Measurable V)
    (ha : ∀ᵐ w ∂P, |X w| ≤ 1) (hh : ∀ᵐ w ∂P, V w ∈ Icc 0 (1^2)) :
    Integrable (fun w => Real.exp (-2*(1*X w-1*V w))) P :=
  adjusted_integrable P X V 1 1 1 hx hv ha hh (-2)

end Tests.VarianceAdjustmentCanary
