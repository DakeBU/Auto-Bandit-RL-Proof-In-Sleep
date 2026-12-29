import BanditRLProof.RL.ChainInterpolation
import Tests.ChainStrip
import Mathlib.Tactic

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace Tests.ChainInterpolationCanary

open BanditRLProof.PolicyGradient Tests.ChainStripCanary

theorem start_basis : chainBasis 1 (table (1/4)) 0 = 1 := rfl

theorem next_basis : chainBasis 1 (table (1/4)) 1 = 2 := by
  norm_num [chainBasis,chainDiscount]

theorem last_basis : chainBasis 1 (table (1/4)) 2 = 13 := by
  norm_num [chainBasis,chainDiscount,right_entry]

theorem starts_small : chainExtension 1 (table (1/4)) 0 = 1/26 := by
  norm_num [chainExtension,chainBasis,chainDiscount,right_entry]

theorem arrives : chainExtension 1 (table (1/4)) 1 = 1/13 := by
  have he := chain_extension_left 1 le_rfl _ valid_quarter
  rw [starts_small] at he
  norm_num [chainDiscount] at he
  linarith

theorem terminal : chainExtension 1 (table (1/4)) 2 = 1/2 := by
  have he := chain_extension_terminal 1 le_rfl _ valid_quarter
  norm_num [right_entry] at he
  exact he

end Tests.ChainInterpolationCanary
