import BanditRLProof.RL.TransitionCharge
import Tests.HitDeviation
import Tests.CoordinateEvent

namespace Tests.TransitionChargeCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration BanditRLProof.RL.TabularExploration
open Tests.HitDeviationCanary
open Tests.CoordinateEventCanary

theorem small_square_case (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    2 * Real.sqrt (p*r) ≤ p/1 + 1*r := by
  exact root_charge p r 1 hp hr (by norm_num)

theorem large_square_case (p r : ℝ) (hp : 0 ≤ p) (hr : 0 ≤ r) :
    2 * Real.sqrt (p*r) ≤ p/4 + 4*r := by
  exact root_charge p r 4 hp hr (by norm_num)

theorem small_product_case (p L y : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ L) (hy : y ∈ Set.Icc 0 (1:ℝ)) :
    coordinateRadius p L 0 * y ≤ p*y/1 + 5 * (1:ℝ)^2 * L / ((0:ℝ)+1) := by
  simpa only [Nat.cast_one,Nat.cast_zero] using bounded_charge p L y 1 0 hp hl (by decide) (by simpa only [Nat.cast_one] using hy)

theorem large_product_case (p L y : ℝ) (hp : 0 ≤ p) (hl : 0 ≤ L) (hy : y ∈ Set.Icc 0 (4:ℝ)) :
    coordinateRadius p L 5 * y ≤ p*y/4 + 5 * (4:ℝ)^2 * L / ((5:ℝ)+1) := by
  exact bounded_charge p L y 4 5 hp hl (by decide) hy

theorem small_total_case (p f : Fin 1 → ℝ) (L : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hl : 0 ≤ L) (hf : ∀ z, f z ∈ Set.Icc 0 (1:ℝ)) :
    (∑ z, coordinateRadius (p z) L 0 * f z) ≤
      (∑ z, p z * f z) / 1 + rowCorrection 1 1 L 0 := by
  simpa only [Nat.cast_one] using coordinate_sum p f L 1 0 hp hl (by decide) (by simpa only [Nat.cast_one] using hf)

theorem large_total_case (p f : Fin 2 → ℝ) (L : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hl : 0 ≤ L) (hf : ∀ z, f z ∈ Set.Icc 0 (4:ℝ)) :
    (∑ z, coordinateRadius (p z) L 5 * f z) ≤
      (∑ z, p z * f z) / 4 + rowCorrection 4 2 L 5 := by
  exact coordinate_sum p f L 4 5 hp hl (by decide) hf

theorem small_functional_case (ν : Measure (Fin 1)) [IsProbabilityMeasure ν]
    (q f : Fin 1 → ℝ) (L : ℝ) (hl : 0 ≤ L)
    (he : ∀ z, |q z - ν.real {z}| ≤ coordinateRadius (ν.real {z}) L 0)
    (hf : ∀ z, f z ∈ Set.Icc 0 (1:ℝ)) :
    |(∑ z, q z * f z) - ∫ z, f z ∂ν| ≤ (∫ z, f z ∂ν) / 1 + rowCorrection 1 1 L 0 := by
  simpa only [Nat.cast_one] using lemma_6_9 ν q f L 1 0 hl (by decide) he (by simpa only [Nat.cast_one] using hf)

theorem large_functional_case (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (q f : Fin 2 → ℝ) (L : ℝ) (hl : 0 ≤ L)
    (he : ∀ z, |q z - ν.real {z}| ≤ coordinateRadius (ν.real {z}) L 5)
    (hf : ∀ z, f z ∈ Set.Icc 0 (4:ℝ)) :
    |(∑ z, q z * f z) - ∫ z, f z ∂ν| ≤ (∫ z, f z ∂ν) / 4 + rowCorrection 4 2 L 5 := by
  exact lemma_6_9 ν q f L 4 5 hl (by decide) he hf

end Tests.TransitionChargeCanary
