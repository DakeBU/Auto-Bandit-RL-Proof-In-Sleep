import BanditRLProof.RL.HoeffdingRadius

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.HoeffdingRadiusCanary

theorem budget_half :
    2 * Real.exp (-(2*2*(1*Real.sqrt (Real.log (2/(1/2))/(2*2)))^2)/1^2) = 1/2 :=
  (radius_exponent 2 1 (1/2) (by norm_num) one_pos (by norm_num) (by norm_num)).2

theorem zero_radius {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ) (a : ℝ)
    (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ w ∂P, X i w ∈ Icc a a) (he : ∀ i, P[X i] = a)
    (d : ℝ) (hd : 0 < d) (hd' : d < 1) :
    1-d ≤ P.real {w | (∑ i, X i w)/n = a} := by
  simpa [sub_eq_zero] using average_radius P n hn X a a a le_rfl hi hm hb he d hd hd'

end Tests.HoeffdingRadiusCanary
