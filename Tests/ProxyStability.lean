import BanditRLProof.RL.ProxyStability

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.ProxyStabilityCanary

theorem reflection {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (s : ℝ≥0)
    (h : HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P) :
    HasSubgaussianMGF (fun w => -X w - P[fun a => -X a]) (s^2) P := by
  simpa using centered_scale P X s h (-1)

theorem independent_unit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) (hi : IndepFun X Y P)
    (hx : HasSubgaussianMGF (fun w => X w - P[X]) 1 P)
    (hy : HasSubgaussianMGF (fun w => Y w - P[Y]) 1 P) :
    HasSubgaussianMGF (fun w => X w + Y w - P[fun a => X a + Y a]) 2 P := by
  have h := centered_pair P X Y 1 1 hi (by simpa using hx) (by simpa using hy)
  rw [NNReal.sq_sqrt] at h
  norm_num at h
  exact h

end Tests.ProxyStabilityCanary
