import BanditRLProof.RL.SupportRadius

open BanditRLProof.RL.BellmanRank

namespace Tests.SupportRadiusCanary

theorem one_action (m : ℕ)
    (hm : supportBatch 1 0 1 1 1 (Real.log 2) ≤ m) :
    supportRadius 1 0 1 1 m (1/2) ≤ 1 :=
  (support_radius 1 0 1 1 m 1 (1/2) (Real.log 2) zero_le_one le_rfl Nat.one_pos
    Nat.one_pos zero_lt_one (by norm_num) (by norm_num) (by norm_num) hm).2

theorem two_actions (m : ℕ)
    (hm : supportBatch 6 2 2 3 (1/2) (Real.log 4) ≤ m) :
    0 < m ∧ supportRadius 6 2 2 3 m (1/4) ≤ 1/2 :=
  support_radius 6 2 2 3 m (1/2) (1/4) (Real.log 4) (by norm_num) (by norm_num)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm

end Tests.SupportRadiusCanary
