import BanditRLProof.RL.RateJump

open Filter
open scoped Topology
open BanditRLProof.RL.BellmanRank

namespace Tests.RateJumpCanary

theorem at_cutoff : jumpRate 1 1 (1/4) = (Real.exp 2)⁻¹ := by
  norm_num [jumpRate]

theorem smaller_failure : jumpRate 1 2 (1/5) = 1/2 := by
  norm_num [jumpRate]

end Tests.RateJumpCanary
