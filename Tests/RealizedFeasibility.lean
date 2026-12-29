import BanditRLProof.RL.RealizedFeasibility

open BanditRLProof.RL.BellmanRank

namespace Tests.RealizedFeasibilityCanary

theorem endpoint :
    () ∈ survivors 1 (Real.sqrt 3 * 2) (fun _ _ _ => 2) 3 := by
  exact realized_feasible 1 3 2 (fun _ _ _ => 2) (fun _ _ _ => 0)
    (fun _ => ()) () (by intro t ht h hh g; norm_num) (by simp) 3 le_rfl

theorem no_rounds (e : ℕ → ℕ → Unit → ℝ) (ε : ℝ) :
    () ∈ survivors 1 (Real.sqrt 0 * ε) e 0 := by
  rw [(prefix_sets 1 _ e).1]
  exact Set.mem_univ _

end Tests.RealizedFeasibilityCanary
