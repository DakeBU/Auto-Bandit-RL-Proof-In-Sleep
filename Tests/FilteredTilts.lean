import BanditRLProof.RL.FilteredTilts

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.FilteredTiltsCanary

theorem two_increments {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ) (t : ℝ)
    (hx : ∀ i < 2, Measurable[F (i+1)] (X i))
    (hi : ∀ i < 2, ∀ u : ℝ, Integrable (fun w => Real.exp (u * X i w)) P)
    (hc : ∀ i < 2, P[fun w => Real.exp (t * X i w) | F i] ≤ᵐ[P] (fun _ => Real.exp 1)) :
    HasMGFUpperBoundAt (fun w => X 0 w + X 1 w) t 2 P := by
  simpa [Finset.sum_range_succ] using filtered_tilts P F 2 X t (fun _ => 1) hx hi hc

theorem previous_two {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (hx : ∀ i < 2, Measurable[F (i+1)] (X i)) :
    Measurable[F 2] (fun w => X 0 w + X 1 w) := by
  simpa [Finset.sum_range_succ] using prefix_measurable F 2 X hx

end Tests.FilteredTiltsCanary
