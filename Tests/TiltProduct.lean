import BanditRLProof.RL.TiltProduct

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.TiltProductCanary

theorem doubled {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → ℝ)
    (h : ∀ u : ℝ, Integrable (fun w => Real.exp (u * X w)) P) :
    Integrable (fun w => Real.exp (-(X w + X w))) P := by
  simpa using tilt_product P X X h h (-1)

theorem reflected_square {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (h : ∀ u : ℝ, Integrable (fun w => Real.exp (u * X w)) P) :
    MemLp (fun w => Real.exp (-X w)) 2 P := by
  simpa using exp_mem_two P X h (-1)

end Tests.TiltProductCanary
