import BanditRLProof.OnlineStirlingBounds

open BanditRL.OnlineBinomial

namespace Tests.OnlineStirlingBoundsCanary

theorem first_factorial :
    Real.sqrt (2*Real.pi) * (1/Real.exp 1) < 1 ∧
    1 < Real.exp (1/12) * (Real.sqrt (2*Real.pi) * (1/Real.exp 1)) := by
  simpa using factorial_bounds 1 le_rfl

theorem constant_lt_three : Real.exp (1/6) * Real.sqrt (2*Real.pi) < 3 := by
  exact (one_div_lt_one_div (by norm_num : (0:ℝ) < 3) (by positivity)).mp third_margin

end Tests.OnlineStirlingBoundsCanary
