import BanditRLProof.OnlineTailDenominator

open BanditRL.OnlineBinomial

namespace Tests.OnlineTailDenominatorCanary

theorem next_after_top (n : ℝ) (hn : 0 < n) : 0 < tailDenom (n+1) n :=
  denominator_pos _ _ hn (by linarith)

theorem at_top (n : ℝ) (hn : 0 < n) : n / tailDenom n n = 1 := by
  rw [denominator_top _ hn.le,div_self hn.ne']

end Tests.OnlineTailDenominatorCanary
