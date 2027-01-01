import BanditRLProof.RL.ProxyTails

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.ProxyTailsCanary

theorem zero_scale {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ)
    (h : HasSubgaussianMGF (fun w => X w - P[X]) 0 P) :
    P.real {w | 1 ≤ |X w - P[X]|} = 0 :=
  (centered_deviation P X 0 (by simpa using h) 1 one_pos).2 rfl

theorem opposite_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ)
    (h : HasSubgaussianMGF (fun w => X w - P[X]) 1 P) :
    P.real {w | 2 ≤ P[X] - X w} ≤ Real.exp (-2) := by
  have hu := ((centered_deviation P X 1 (by simpa using h) 2 (by norm_num)).1 one_pos).2.1
  norm_num at hu
  exact hu

end Tests.ProxyTailsCanary
