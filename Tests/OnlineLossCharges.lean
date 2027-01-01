import BanditRLProof.OnlineLossCharges
import Tests.OnlineLossBoundary
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace Tests.OnlineLossChargesCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineLossBoundaryCanary

theorem empty_prefix :
    (∑ t ∈ range 0, if t < ⌊lossBoundary 2 1 0⌋₊ then (3:ℝ)^2/(2*2*((t:ℝ)+1)) else 0) ≤
      3^2/(2*2)*(1+Real.log (lossBoundary 2 1 0)) :=
  early_harmonic_cost 2 1 (by norm_num) zero_le_one 3 0 le_rfl 0

theorem signed_cap (T : ℕ) :
    (∑ t ∈ range T, if t < ⌊lossBoundary 2 1 0⌋₊ then (-1:ℝ)^2/(2*2*((t:ℝ)+1)) else 0) ≤
      (-1)^2/(2*2)*(1+Real.log (lossBoundary 2 1 0)) :=
  early_harmonic_cost 2 1 (by norm_num) zero_le_one (-1) 0 le_rfl T

theorem constant_charge (T : ℕ) :
    (∑ t ∈ range T, (1:ℝ)^2 / (2*2*((t:ℝ)+1))) ≤
      1^2/(2*2)*(1+Real.log (lossBoundary 2 1 0)) + (∑ _t ∈ range T, (1:ℝ))/(2*(1+0)) :=
  split_harmonic_cost 2 1 (by norm_num) zero_le_one 1 0 le_rfl T
    (fun _ => 1) (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num)

theorem no_slope_charge :
    (∑ t ∈ range 4, (0:ℝ)^2 / (2*1*((t:ℝ)+1))) ≤
      0^2/(2*1)*(1+Real.log (lossBoundary 1 0 2)) + (∑ _t ∈ range 4, (0:ℝ))/(2*(1+2)) :=
  split_harmonic_cost 1 0 zero_lt_one le_rfl 0 2 (by norm_num) 4
    (fun _ => 0) (fun _ => 0) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num)

theorem negative_regret : (-3:ℝ) ≤ 2*0+1 :=
  absorb_played_charge 0 2 (-3) le_rfl (by norm_num) (by norm_num)

theorem positive_zero_cost : (2:ℝ) ≤ 2*1+1 :=
  absorb_played_charge 1 0 2 zero_le_one le_rfl (by norm_num)

end Tests.OnlineLossChargesCanary
