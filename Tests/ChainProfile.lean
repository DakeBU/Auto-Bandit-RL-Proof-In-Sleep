import BanditRLProof.RL.ChainProfile
import Tests.ChainDiscount
import Tests.ChainComparison
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.ChainProfileCanary

open BanditRLProof.PolicyGradient Tests.ChainDiscountCanary Tests.ChainComparisonCanary

def candidateOne (i : ℕ) : ℝ := if i = 0 then 2/13 else if i = 1 then 4/13 else 2

theorem at_start : candidateOne 0 = chainDiscount 1 * candidateOne 1 := by
  norm_num [candidateOne,chainDiscount]

theorem at_middle (j : ℕ) (hj : j < 1) :
    candidateOne (j+1) = chainDiscount 1 *
      ((1/4) * candidateOne (j+2) + (1-1/4) * candidateOne j) := by
  have he : j = 0 := by omega
  rw [he]
  norm_num [candidateOne,chainDiscount]

theorem terminal_one : candidateOne 2 ≤ ((1:ℕ):ℝ)+1 := by
  norm_num [candidateOne]

theorem compare_one :
    ∀ i ≤ 1+1, candidateOne i ≤ ((((1:ℕ):ℝ)+1) / 3^(1+1)) * chainWeight 1 i := by
  exact chain_value_profile 1 (fun _ => 1/4) candidateOne
    (fun _ _ => by norm_num) at_start at_middle terminal_one

theorem bound_one : (2:ℝ)/13 ≤ 4/3 := by
  have h := chain_value_upper 1 (fun _ => 1/4) candidateOne
    (fun _ _ => by norm_num) at_start at_middle terminal_one
  convert h using 1
  norm_num

theorem empty_profile :
    ∀ i ≤ 0+1, (0:ℝ) ≤ ((((0:ℕ):ℝ)+1) / 3^(0+1)) * chainWeight 0 i := by
  exact chain_value_profile 0 (fun _ => 5) (fun _ => 0)
    (fun j hj => by omega) (by simp) (fun j hj => by omega) (by norm_num)

end Tests.ChainProfileCanary
