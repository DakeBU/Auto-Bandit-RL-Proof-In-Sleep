import BanditRLProof.RL.AzumaDeviation

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.AzumaDeviationCanary

theorem no_increments {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ) (X : ℕ → Ω → ℝ)
    (e : ℝ) (he : 0 < e) :
    P.real {w | e ≤ |∑ i ∈ Finset.range 0, X i w|} ≤ 2*(0:ℝ) := by
  simpa only [Finset.sum_range_zero,if_pos rfl] using
    (azuma_tails P F 0 X (fun _ => 1) (by simp) (by simp) (by simp) (by simp) e he).2.2

theorem zero_signed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (h : HasSubgaussianMGF Y 0 P) :
    P.real {w | 1 ≤ -Y w} = 0 := by
  apply le_antisymm _ measureReal_nonneg
  simpa using (proxy_closed P Y 0 h 1 one_pos).2.1

end Tests.AzumaDeviationCanary
