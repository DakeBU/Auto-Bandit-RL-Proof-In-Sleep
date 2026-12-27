import BanditRLProof.RL.ChainNeighbors
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.ChainNeighborsCanary

open BanditRLProof.PolicyGradient

theorem no_interior : (chainIndex 0 1).val = 1 :=
  chain_index_nat 0 1 le_rfl

theorem clipped_index : chainIndex 3 9 = chainIndex 3 4 := by
  norm_num [chainIndex]

theorem first_for_last :
    chainMove 4 (chainIndex 4 0,3) = chainIndex 4 1 :=
  chain_move_start 4 3

theorem enter_terminal :
    chainMove 4 (chainIndex 4 4,0) = chainIndex 4 5 :=
  chain_move_middle 4 3 (by decide) 0

theorem go_left :
    chainMove 4 (chainIndex 4 1,1) = chainIndex 4 0 := by
  simpa using chain_move_middle 4 0 (by decide) 1

theorem last_other :
    chainMove 4 (chainIndex 4 4,3) = chainIndex 4 3 := by
  simpa using chain_move_middle 4 3 (by decide) 3

theorem absorbed (a : Fin 4) :
    chainMove 4 (chainIndex 4 5,a) = chainIndex 4 5 :=
  chain_move_absorb 4 a

end Tests.ChainNeighborsCanary
