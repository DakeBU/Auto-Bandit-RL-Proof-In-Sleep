import BanditRLProof.RL.ThirdRemainder

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.ThirdRemainderCanary

theorem boundary_below_three :
    Real.exp (5/2) ≤ 1 + 5/2 + (5/2)^2 / (2*(1-(5/2)/3)) :=
  third_remainder _ _ (by norm_num) (by norm_num)

theorem negative_value :
    Real.exp (-1) ≤ 1 + (-1) + (-1)^2 / (2*(1-1/3)) :=
  third_remainder _ _ (by norm_num) (by norm_num)

end Tests.ThirdRemainderCanary
