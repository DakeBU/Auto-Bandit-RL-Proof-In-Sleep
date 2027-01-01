import BanditRLProof.RL.ConditionalBernstein
import BanditRLProof.RL.ActivityFiltration

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.ConditionalBernsteinCanary

theorem unknown_sign :
    let G := MeasurableSpace.comap fourInfo inferInstance
    fourLaw[fun w => Real.exp (1*fourStep w) | G] ≤ᵐ[fourLaw]
      (fun w => 1 + 1^2/(2*(1-1*1/3))*fourLaw[fun a => fourStep a ^ 2 | G] w) := by
  obtain ⟨hp,hi,ha,h0,_⟩ := four_conditioning
  letI : IsProbabilityMeasure fourLaw := hp
  exact (conditional_bernstein fourLaw (MeasurableSpace.comap fourInfo inferInstance)
    (measurable_iff_comap_le.mp (measurable_of_finite _)) fourStep 1 1
    (measurable_of_finite _) hi (Filter.Eventually.of_forall ha) h0
    one_pos.le one_pos.le (by norm_num)).2

theorem second_full {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (hx : Measurable X)
    (ha : ∀ᵐ w ∂P, |X w| ≤ 2) :
    ∀ᵐ w ∂P, P[fun a => X a ^ 2 | mΩ] w ∈ Icc 0 (2^2) :=
  conditional_square P le_rfl X 2 hx ha

end Tests.ConditionalBernsteinCanary
