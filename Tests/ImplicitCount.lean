import BanditRLProof.RL.ImplicitCount

open Filter
open scoped Topology
open BanditRLProof.RL.BellmanRank

namespace Tests.ImplicitCountCanary

theorem no_count_eight :
    ¬ ∃ t : ℕ, 0 < t ∧ t = rankRounds 1 1 1 1 (jumpRate 8 1 ((1/2)/t)) := by
  simpa [rankRounds] using implicit_count 8 (by norm_num)

theorem threshold_round :
    jumpRate 1 1 ((1/2)/2) = (Real.exp 2)⁻¹ := by
  simpa using jump_branches 1 2 (by decide)

end Tests.ImplicitCountCanary
