import BanditRLProof.RL.BernsteinRadius

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.BernsteinRadiusCanary

theorem no_linear_correction (n d : ℝ) (hn : 0 < n) (hd : 0 < d) (hd' : d < 1) :
    0 < Real.sqrt (2*1*Real.log (2/d)/n) := by
  simpa using (bernstein_invert n 0 1 d hn le_rfl one_pos hd hd').1

theorem zero_radius {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin 2 → Ω → ℝ) (hi : iIndepFun X P)
    (hm : ∀ i, Measurable (X i)) (he : ∀ i, P[X i] = 1)
    (hv : ∀ i, Var[X i; P] ≤ 0) (hb : ∀ i, ∀ᵐ w ∂P, |X i w-1| ≤ 0) :
    1-1/2 ≤ P.real {w | (∑ i, X i w)/2 = 1} := by
  simpa [abs_nonpos_iff,sub_eq_zero] using
    bernstein_radius P 2 (by decide) X 0 0 1 le_rfl hi hm he (by simpa using hv) hb
      (1/2) (by norm_num) (by norm_num)

end Tests.BernsteinRadiusCanary
