import BanditRLProof.RL.BernsteinMoment

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.BernsteinMomentCanary

theorem unit_tilt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hm : AEMeasurable Y P)
    (hb : ∀ᵐ w ∂P, |Y w| ≤ 1) (h0 : P[Y] = 0) (hv : (∫ w, Y w ^ 2 ∂P) ≤ 1) :
    mgf Y P 1 ≤ Real.exp (1^2 / (2*(1-1*1/3)) * 1) :=
  bernstein_moment P Y 1 1 1 hm hb h0 hv (by norm_num) (by norm_num)

theorem finite_square {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (hm : AEMeasurable Y P)
    (hb : ∀ᵐ w ∂P, |Y w| ≤ 2) : Integrable (fun w => (Y w)^2) P :=
  (bounded_square P Y 2 hm hb).integrable_sq

end Tests.BernsteinMomentCanary
