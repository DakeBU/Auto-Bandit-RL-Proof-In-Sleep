import BanditRLProof.RL.BernsteinAverage

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.BernsteinAverageCanary

theorem constant_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin 2 → Ω → ℝ) (hm : ∀ i, Measurable (X i))
    (he : ∀ i, P[X i] = 3) (hv : ∀ i, Var[X i; P] ≤ 0)
    (hb : ∀ i, ∀ᵐ w ∂P, |X i w-3| ≤ 1) :
    ∀ᵐ w ∂P, (∑ i, X i w)/2 = 3 := by
  simpa using zero_variance_average P 2 (by decide) X 1 3 hm he hv hb

theorem reflected_average {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin 2 → Ω → ℝ) (hi : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (he : ∀ i, P[X i] = 3)
    (hv : ∀ i, Var[X i; P] ≤ (-1)^2) (hb : ∀ i, ∀ᵐ w ∂P, |X i w-3| ≤ 2) :
    P.real {w | 1 ≤ 3-(∑ i, X i w)/2} ≤ Real.exp (-(2*1^2)/(2*(-1)^2+(2/3)*2*1)) := by
  have h := (bernstein_tails P 2 (by decide) X 2 (-1) 3 (by norm_num) hi hm he hv hb 1 one_pos).2.1
  norm_num at h ⊢
  exact h

end Tests.BernsteinAverageCanary
