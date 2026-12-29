import BanditRLProof.RL.OptimisticSelection

open BanditRLProof.RL.BellmanRank

namespace Tests.OptimisticSelectionCanary

theorem fixed_ties :
    ∃ g : Bool, ∀ e, optimistic 1 0 (fun _ => 1) e 0 g := by
  refine ⟨true,fun e => ⟨?_,fun _ _ => le_rfl⟩⟩
  rw [(prefix_sets 1 0 e).1]
  exact Set.mem_univ _

theorem unseen_future :
    ∃ choose : (ℕ → ℕ → Bool → ℝ) → ℕ → Bool,
      ∀ e t, choose e t = choose (fun i h g => if i < t then e i h g else 27) t := by
  obtain ⟨choose,_,hp⟩ := optimistic_selection 2 1 (fun b : Bool => if b then 2 else 1)
  exact ⟨choose,fun e t => hp _ _ _ fun i hi _ _ _ => (if_pos hi).symm⟩

end Tests.OptimisticSelectionCanary
