import BanditRLProof.RL.EnergyProduct

open BanditRLProof.RL.BellmanRank

namespace Tests.EnergyProductCanary

theorem unit_budget :
    (Real.sqrt 5 * Real.sqrt 8)^2 = 40 := by
  rw [mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt (by norm_num)]
  norm_num

theorem two_round_budget :
    (2 * Real.sqrt 9 * Real.sqrt 8)^2 ≤ 40 * 2^3 := by
  have h := (energy_product 2 1 2 1 1 1 1 8 (by decide) zero_lt_one zero_le_one
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num at h ⊢
  exact h

end Tests.EnergyProductCanary
