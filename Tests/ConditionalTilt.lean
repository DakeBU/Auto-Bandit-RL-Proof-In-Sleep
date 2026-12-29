import BanditRLProof.RL.ConditionalTilt

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.ConditionalTiltCanary

theorem full_history {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (f g : Ω → ℝ) (hf : Measurable f)
    (hp : ∀ w, 0 ≤ f w) (hi : Integrable f P) (hj : Integrable g P)
    (hk : Integrable (f*g) P) (hc : P[g | mΩ] ≤ᵐ[P] (fun _ => 1)) :
    (∫ w, f w * g w ∂P) ≤ ∫ w, f w ∂P := by
  simpa using tower_multiplier P le_rfl f g 1 hf hp hi hj hk hc

theorem fixed_negative {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ) (X Y : Ω → ℝ)
    (hx : Measurable[F 0] X) (ha : HasMGFUpperBoundAt X (-1) 2 P)
    (hi : ∀ u : ℝ, Integrable (fun w => Real.exp (u * Y w)) P)
    (hc : P[fun w => Real.exp (-1 * Y w) | F 0] ≤ᵐ[P] (fun _ => Real.exp (-2))) :
    HasMGFUpperBoundAt (fun w => X w + Y w) (-1) 0 P := by
  simpa using conditional_tilt P (F 0) (F.le 0) X Y (-1) 2 (-2) hx ha hi hc

end Tests.ConditionalTiltCanary
