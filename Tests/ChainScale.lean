import BanditRLProof.RL.ChainScale
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.ChainScaleCanary

open BanditRLProof.PolicyGradient

theorem at_zero : chainScale 0 0 0 = 1/3 := by
  norm_num [chainScale]

theorem zero_factor : chainScale 2 0 1 = 0 := by
  norm_num [chainScale]

theorem first_scale : chainScale 1 1 1 = 16/9 := by
  norm_num [chainScale]

theorem next_scale : chainScale 1 2 2 = 512/9 := by
  norm_num [chainScale]

theorem terminal_zero_order : 2 ≤ chainScale 1 1 0 * chainWeight 1 2 := by
  have he := chain_scale_terminal 1 1 0 le_rfl
  norm_num at he
  exact he

end Tests.ChainScaleCanary
