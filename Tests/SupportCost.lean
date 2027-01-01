import BanditRLProof.RL.SupportCost

open BanditRLProof.RL.BellmanRank

namespace Tests.SupportCostCanary

theorem two_of_four :
    Real.log (Fintype.card ↥(BanditRLProof.RL.UniformLoss.choices 4 2) : ℝ) ≤
      2 * Real.log (Real.exp 1 * 4 / 2) := by
  have h := (BanditRLProof.RL.UniformLoss.count_subsets 4 2 (by decide) (by decide)).1
  simpa using support_cost 4 2 _ (by decide) (by decide) h
    (fun _ hi => (Finset.mem_powersetCard.mp hi).2)

theorem one_family (i : Finset (Fin 8)) (hi : i.card = 3) :
    Real.log (Fintype.card ↥({i} : Finset (Finset (Fin 8))) : ℝ) ≤
      3 * Real.log (Real.exp 1 * 8 / 3) := by
  simpa using support_cost 8 3 {i} (by decide) (by decide)
    (Finset.singleton_nonempty i) (by simpa using hi)

end Tests.SupportCostCanary
