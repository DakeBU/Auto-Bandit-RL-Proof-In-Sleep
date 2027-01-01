import BanditRLProof.RL.ChainDiscount
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.ChainDiscountCanary

open BanditRLProof.PolicyGradient

theorem discount_at_zero : chainDiscount 0 = 0 := by
  norm_num [chainDiscount]

theorem discount_at_four : chainDiscount 4 = 4/5 := by
  norm_num [chainDiscount]

theorem discount_cost_four : (1-chainDiscount 4) * 5 = 1 := by
  have h := chain_discount_cost 4
  norm_num at h
  exact h

theorem terminal_capacity (H : ℕ) : (1-chainDiscount H)⁻¹ = (H:ℝ)+1 := by
  apply inv_eq_of_mul_eq_one_right
  exact chain_discount_cost H

theorem weight_origin : chainWeight 4 0 = 9 := by
  norm_num [chainWeight]

theorem weight_far : chainWeight 4 5 = 251 := by
  norm_num [chainWeight]

theorem positive_weight : 0 < chainWeight 0 0 :=
  chain_weight_positive 0 0

end Tests.ChainDiscountCanary
