import BanditRLProof.RL.ChainComparison
import Tests.ChainDiscount
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.ChainComparisonCanary

open BanditRLProof.PolicyGradient Tests.ChainDiscountCanary

theorem shifted_left : chainDiscount 4 * chainWeight 4 1 < chainWeight 4 0 := by
  norm_num [chainDiscount,chainWeight]

theorem raw_left_failure : ¬ chainDiscount 4 * (3:ℝ)^1 ≤ 3^0 := by
  norm_num [chainDiscount]

theorem critical_weight :
    (1/4)*chainWeight 4 2 + (1-1/4)*chainWeight 4 0 = chainWeight 4 1 := by
  norm_num [chainWeight]

theorem over_quarter :
    chainWeight 4 1 < (1/3)*chainWeight 4 2 + (1-1/3)*chainWeight 4 0 := by
  norm_num [chainWeight]

theorem weight_negative :
    (-1)*chainWeight 1 2 + (1-(-1))*chainWeight 1 0 ≤ chainWeight 1 1 :=
  chain_weight_interior 1 0 (-1) (by norm_num)

theorem empty_interior :
    ∀ i ≤ 0+1, (0:ℝ) ≤ 0 * chainWeight 0 i := by
  apply chain_comparison 0 (fun _ => 10) (fun _ => 0) 0 le_rfl
  · intro j hj
    omega
  · norm_num
  · intro j hj
    omega
  · norm_num

theorem nonzero_forcing :
    ∀ i ≤ 1+1, chainWeight 1 i ≤ 1 * chainWeight 1 i := by
  apply chain_comparison 1 (fun _ => 1/4) (chainWeight 1) 1 zero_le_one
  · intro j _
    norm_num
  · norm_num
  · intro j hj
    have he : j = 0 := by omega
    rw [he]
    norm_num [chainWeight,chainDiscount]
  · norm_num

end Tests.ChainComparisonCanary
