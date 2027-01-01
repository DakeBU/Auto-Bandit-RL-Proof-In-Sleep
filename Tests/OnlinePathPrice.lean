import BanditRLProof.OnlinePathPrice
import Tests.OnlineOffsetWindow
import Mathlib.Tactic

open Finset BanditRLProof.KLUCB BanditRL.OnlineExperts BanditRL.OnlineKT BanditRL.OnlineBinomial
noncomputable section
namespace Tests.OnlinePathPriceCanary

open BanditRL.OnlineLower Tests.OnlineOffsetWindowCanary

theorem alternating_bound :
    Real.exp (2*bernoulliKLCore (1/2+0/2) (1/2)) ≤
      fixedFactor (fun t => if t = 0 then 2 else -2) 2
        (empiricalRate (fun t => if t = 0 then 2 else -2) 2 2) := by
  simpa using path_exponential 2 0 (by decide) 2 (by norm_num)
    (fun t => if t = 0 then 2 else -2) (by intro t _; by_cases ht : t = 0 <;> simp [ht]) (by simp)

theorem full_price : imbalancePrice 4 2 (-8) = 9/2 := by
  norm_num [imbalancePrice, show Real.sqrt 4 = 2 by norm_num]

theorem zero_price : imbalancePrice 7 8 0 = 3/2 := by
  norm_num [imbalancePrice]

theorem starting_balance :
    7 * fixedFactor (fun _ => -2) 2 (empiricalRate (fun _ => -2) 2 2) = 28 := by
  norm_num [fixedFactor,empiricalRate,ktPrefix,prod_range_succ,sum_range_succ]

theorem optimal_product :
    fixedFactor (fun _ => -2) 2 (empiricalRate (fun _ => -2) 2 2) = 4 := by
  norm_num [fixedFactor,empiricalRate,ktPrefix,prod_range_succ,sum_range_succ]

theorem scale_matters :
    (7:ℝ) * fixedFactor (fun _ => -2) 2 (empiricalRate (fun _ => -2) 2 2) ≠
      fixedFactor (fun _ => -2) 2 (empiricalRate (fun _ => -2) 2 2) := by
  rw [starting_balance, optimal_product]
  norm_num

end Tests.OnlinePathPriceCanary
