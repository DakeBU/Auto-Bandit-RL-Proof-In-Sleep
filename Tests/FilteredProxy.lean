import BanditRLProof.RL.FilteredProxy

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.FilteredProxyCanary

theorem opposite_tilt (n : ℕ) (s : ℕ → ℝ≥0) :
    (∑ i ∈ Finset.range n, (-2:ℝ)^2 * (s i:ℝ)^2 / 2) =
      ((∑ i ∈ Finset.range n, (s i)^2 : ℝ≥0):ℝ) * 2^2 / 2 := by
  simpa only [neg_sq] using square_budget n s (-2)

theorem first_step {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ) (Y : Ω → ℝ)
    (hx : Measurable[F 1] Y)
    (hi : ∀ t : ℝ, Integrable (fun w => Real.exp (t * Y w)) P)
    (hc : ∀ t : ℝ, P[fun w => Real.exp (t * Y w) | F 0] ≤ᵐ[P]
      (fun _ => Real.exp (t^2 / 2))) :
    HasSubgaussianMGF Y 1 P := by
  have hm := filtered_proxy P F 1 (fun _ => Y) (fun _ => 1)
    (by simpa using hx) (by simpa using hi) (by simpa using hc)
  simpa using hm

end Tests.FilteredProxyCanary
