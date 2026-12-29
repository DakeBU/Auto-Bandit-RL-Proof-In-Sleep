import BanditRLProof.OnlineBinomialTail

open MeasureTheory ProbabilityTheory BanditRLProof.KLUCB
open scoped NNReal
open BanditRL.OnlineBinomial

namespace Tests.OnlineBinomialTailCanary

theorem at_center {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (m : ℕ) (hm : 1 ≤ m) (h : HasLaw X (fairBinomial (2*m)) P) :
    (1/3:ℝ) ≤ P.real {ω | m ≤ X ω} := by
  have hkl : bernoulliKLCore (1/2) (1/2) = 0 := by norm_num [bernoulliKLCore]
  have ht := fair_interior P X m 0 hm hm h
  have hu := ht.2.trans ht.1
  norm_num [hkl] at hu
  exact hu

theorem two_successes {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℕ) (h : HasLaw X (fairBinomial 2) P) :
    P.real {ω | 2 ≤ X ω} = 1/4 := by
  have ht := (fair_top P X 1 le_rfl h).1
  norm_num at ht
  exact ht

end Tests.OnlineBinomialTailCanary
