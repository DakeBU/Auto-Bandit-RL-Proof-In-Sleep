import BanditRLProof.RL.CenteredProxy

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.CenteredProxyCanary

theorem degenerate_law {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (h : HasLaw X (gaussianReal 0 0) P) :
    P[X] = 0 ∧ HasSubgaussianMGF (fun w => X w - P[X]) 0 P := by
  simpa using gaussian_centered P X 0 (by simpa using h)

theorem tilt_integrable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ) (s : ℝ≥0)
    (h : HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P) :
    Integrable X P ∧ Integrable (fun w => Real.exp ((-1:ℝ) * (X w - P[X]))) P :=
  ⟨((centered_expression P X s).mp h).1,(((centered_expression P X s).mp h).2 (-1)).1⟩

end Tests.CenteredProxyCanary
