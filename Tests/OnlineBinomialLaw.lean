import BanditRLProof.OnlineBinomialLaw

open MeasureTheory ProbabilityTheory
open scoped NNReal
open BanditRL.OnlineBinomial

namespace Tests.OnlineBinomialLawCanary

theorem empty_tail {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (n : ℕ) (h : HasLaw X (fairBinomial n) P) :
    P.real {ω | n+1 ≤ X ω} = 0 := by
  rw [fair_tail_sum P X _ _ h]
  simp [chooseTail,Finset.Icc_eq_empty_of_lt]

theorem zero_trials {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (h : HasLaw X (fairBinomial 0) P) :
    P.real {ω | 0 ≤ X ω} = 1 := by
  rw [fair_tail_sum P X _ _ h]
  simp [chooseTail]

end Tests.OnlineBinomialLawCanary
