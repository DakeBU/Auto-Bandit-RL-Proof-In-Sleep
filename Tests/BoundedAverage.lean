import BanditRLProof.RL.BoundedAverage

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.BoundedAverageCanary

theorem two_bounded {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin 2 → Ω → ℝ) (m : ℝ)
    (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ w ∂P, X i w ∈ Icc (0:ℝ) 1) (he : ∀ i, P[X i] = m) :
    P.real {w | (1/2:ℝ) ≤ (X 0 w + X 1 w)/2 - m} ≤ Real.exp (-1) := by
  have h := ((average_tails P 2 (by decide) X 0 1 m zero_le_one hi hm hb he
    (1/2) (by norm_num)).1 zero_lt_one).1
  norm_num at h
  exact h

theorem collapsed_interval {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n) (X : Fin n → Ω → ℝ) (a : ℝ)
    (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ w ∂P, X i w ∈ Icc a a) (he : ∀ i, P[X i] = a) :
    P.real {w | 1 ≤ |(∑ i, X i w)/n - a|} = 0 :=
  (average_tails P n hn X a a a le_rfl hi hm hb he 1 one_pos).2 rfl

end Tests.BoundedAverageCanary
