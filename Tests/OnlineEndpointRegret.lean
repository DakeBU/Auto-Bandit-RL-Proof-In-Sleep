import BanditRLProof.OnlineEndpointRegret
import Tests.OnlineSignTape
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineEndpointRegretCanary

open BanditRL.OnlineLower Tests.OnlineSignTapeCanary

theorem positive_both : linearCost midpoint (signTape (1:ℝ) 1 ![true,true]) 2 2 = 3 := by
  have hi (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y
  norm_num [linearCost,BanditRL.OnlineLearning.comparatorRegret,linearRun,linearLoss,
    signTape,Finset.sum_range_succ,signedOutcome,Tests.OnlineSignTapeCanary.midpoint]
  all_goals simp only [hi]
  all_goals norm_num

theorem negative_both : linearCost midpoint (signTape (1:ℝ) 1 ![false,false]) 5 2 = 3 := by
  have hi (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y
  norm_num [linearCost,BanditRL.OnlineLearning.comparatorRegret,linearRun,linearLoss,
    signTape,Finset.sum_range_succ,signedOutcome,Tests.OnlineSignTapeCanary.midpoint]
  all_goals simp only [hi]
  all_goals norm_num

theorem mixed_pair : linearCost midpoint (signTape (1:ℝ) 1 ![true,false]) 5 2 = 0 := by
  norm_num [linearCost,BanditRL.OnlineLearning.comparatorRegret,linearRun,linearLoss,
    signTape,Finset.sum_range_succ,signedOutcome,Tests.OnlineSignTapeCanary.midpoint]

theorem fixed_end_mean (A : LinearPolicy (E := ℝ)) :
    cubeMean 2 (fun w => linearCost A (signTape (1:ℝ) 1 w) 2 2) = 0 :=
  sign_linear_mean _ _ _ _ _

theorem both_end_mean (A : LinearPolicy (E := ℝ)) :
    cubeMean 2 (fun w => max (linearCost A (signTape (1:ℝ) 1 w) 5 2)
      (linearCost A (signTape (1:ℝ) 1 w) 2 2)) = 3/2 := by
  have hi (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y
  rw [sign_endpoint_mean _ _ _ _ _ (by norm_num [hi]) (by norm_num)]
  have he := walk_absolute_recurrence 0
  rw [walk_absolute_initial.1,walk_absolute_initial.2] at he
  norm_num at he
  norm_num [← he]

end Tests.OnlineEndpointRegretCanary
