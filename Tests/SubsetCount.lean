import BanditRLProof.RL.SubsetCount

open Filter
open BanditRLProof.RL.UniformLoss

namespace Tests.SubsetCountCanary

theorem all_coordinates (D : ℕ) (hd : 0 < D) : (choices D D).card = 1 := by
  rw [(count_subsets D D hd le_rfl).2.1,Nat.choose_self]

theorem pairs_on_four : (choices 4 2).card = 6 := by
  rw [(count_subsets 4 2 (by decide) (by decide)).2.1]
  decide

end Tests.SubsetCountCanary
