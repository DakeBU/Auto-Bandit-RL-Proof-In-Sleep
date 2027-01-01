import BanditRLProof.RL.ForwardChain
import Tests.ChainDiscount
import Tests.ChainComparison
import Tests.ChainProfile
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.ForwardChainCanary

open BanditRLProof.PolicyGradient Tests.ChainDiscountCanary Tests.ChainComparisonCanary Tests.ChainProfileCanary

def straightFour (i : ℕ) : ℝ := chainDiscount 4 ^ (5-i) * 5

theorem straight_step (i : ℕ) (hi : i ≤ 4) :
    straightFour i = chainDiscount 4 * straightFour (i+1) := by
  unfold straightFour
  rw [show 5-i = 5-(i+1)+1 by omega, pow_succ]
  ring

theorem terminal_four : straightFour (4+1) = (4:ℝ)+1 := by
  norm_num [straightFour]

theorem straight_initial : straightFour 0 = 1024/625 := by
  rw [chain_forward_return 4 straightFour straight_step terminal_four]
  norm_num [chainDiscount]

theorem discount_one_bound : (1:ℝ)/8 ≤ chainDiscount 1 ^ 2 :=
  chain_discount_lower 1 le_rfl

theorem zero_is_excluded : chainDiscount 0 ^ (0+1) < (1:ℝ)/8 := by
  norm_num [chainDiscount]

theorem forward_four : ((4:ℝ)+1)/8 ≤ straightFour 0 :=
  chain_forward_lower 4 (by decide) straightFour straight_step terminal_four

theorem gap_at_four :
    (205:ℝ)/648 ≤ straightFour 0 - (if (0:ℕ) = 5 then 5 else (0:ℝ)) := by
  let V (i : ℕ) : ℝ := if i = 5 then 5 else 0
  have he := chain_recurrence_gap 4 (by decide) (fun _ => 0) V straightFour
    (straightFour 0) (fun _ _ => by norm_num) (by norm_num [V])
    (fun j hj => by
      have ha : j+1 ≠ 5 := by omega
      have hb : j ≠ 5 := by omega
      simp [V,ha,hb]) (by norm_num [V]) straight_step terminal_four le_rfl
  convert he using 1
  norm_num

end Tests.ForwardChainCanary
