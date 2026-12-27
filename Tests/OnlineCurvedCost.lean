import BanditRLProof.OnlineCurvedCost
import Tests.OnlineLossBoundary
import Tests.OnlineLossCharges
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace Tests.OnlineCurvedCostCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineLossBoundaryCanary Tests.OnlineLossChargesCanary

theorem first_loss :
    (∑ _t ∈ range 1, (1:ℝ)) - 0 ≤ curvedLogBound 2 2 2 0 :=
  curved_log_cost 2 2 (by norm_num) (by norm_num) 2 0 le_rfl 1 (fun _ => 2)
    (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
    (fun _ _ => by norm_num) (by norm_num)

theorem no_observations :
    (∑ _t ∈ range 0, (3:ℝ)) - 0 ≤ curvedLogBound 1 0 0 0 :=
  curved_log_cost 1 0 zero_lt_one le_rfl 0 0 le_rfl 0 (fun _ => 3)
    (fun _ => 3) (by simp) (by simp) (by simp) (by simp)

theorem bound_at_zero :
    curvedLogBound 2 2 2 0 = 2*(1+Real.log 3)+1 := by
  norm_num [curvedLogBound]

theorem equality_cost :
    curvedLogBound 2 2 2 1 ≤
      (curvedLogBound 2 2 2 0 / Real.log 2 + 2^2/2)*Real.log (1+1) :=
  curved_log_order 2 2 (by norm_num) (by norm_num) 2 1 le_rfl

theorem zero_constant (M : ℝ) (h : 1 ≤ M) :
    curvedLogBound 1 0 0 M ≤
      (curvedLogBound 1 0 0 0 / Real.log 2 + 0^2/1)*Real.log (1+M) :=
  curved_log_order 1 0 zero_lt_one le_rfl 0 M h

end Tests.OnlineCurvedCostCanary
