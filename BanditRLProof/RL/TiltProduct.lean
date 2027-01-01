import BanditRLProof.ConcentrationFixedMGF

/-!
Agarwal et al., June 27, 2026. Theorem A.5 on p. 190. Establish exponential integrability
for sums by taking the second moment at twice the tilt.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem exp_mem_two {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : Ω → ℝ) (h : ∀ u : ℝ, Integrable (fun w => Real.exp (u * X w)) P)
    (t : ℝ) : MemLp (fun w => Real.exp (t * X w)) 2 P := by
  rw [memLp_two_iff_integrable_sq (h t).1]
  simpa only [sq,← Real.exp_add,← two_mul,← mul_assoc] using h (2*t)

theorem tilt_product :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ), (∀ u : ℝ, Integrable (fun w => Real.exp (u * X w)) P) →
    (∀ u : ℝ, Integrable (fun w => Real.exp (u * Y w)) P) →
    ∀ t : ℝ, Integrable (fun w => Real.exp (t * (X w + Y w))) P := by
  intro Ω _ P _ X Y hx hy t
  have hp := (exp_mem_two P X hx t).integrable_mul (exp_mem_two P Y hy t)
  simpa only [Pi.mul_def,mul_add,Real.exp_add] using hp

end BanditRLProof.RL.ScalarConcentration
