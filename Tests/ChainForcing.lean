import BanditRLProof.RL.ChainForcing
import Tests.ChainScale
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.ChainForcingCanary

open BanditRLProof.PolicyGradient Tests.ChainScaleCanary

theorem opposite_sign :
    chainDiscount 1 * ((((0:ℕ):ℝ)+1) * ((-1)+0)) ≤
      (1-chainDiscount 1) * chainScale 1 1 1 * chainWeight 1 1 := by
  exact chain_scale_forcing 1 1 0 0 le_rfl (-1) 0
    (by norm_num [chainScale,chainWeight]) (by norm_num [chainScale,chainWeight])

theorem saturated :
    chainDiscount 1 * ((((0:ℕ):ℝ)+1) * ((22/9)+(2/3))) ≤
      (1-chainDiscount 1) * chainScale 1 1 1 * chainWeight 1 1 := by
  exact chain_scale_forcing 1 1 0 0 le_rfl (22/9) (2/3)
    (by norm_num [chainScale,chainWeight]) (by norm_num [chainScale,chainWeight])

theorem reflected : chainDiscount 4 * chainScale 4 2 1 * chainWeight 4 1 ≤
    chainScale 4 2 1 * chainWeight 4 0 :=
  chain_scale_left 4 2 1

theorem neighbors : chainWeight 5 5 + chainWeight 5 3 ≤ 4 * chainWeight 5 4 :=
  chain_weight_neighbors 5 3

end Tests.ChainForcingCanary
