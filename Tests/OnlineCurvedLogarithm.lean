import BanditRLProof.OnlineCurvedLogarithm
import Tests.OnlineLossBoundary
import Tests.OnlineLossCharges
import Tests.OnlineCurvedCost
import Tests.OnlineCurvedEnergy
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace Tests.OnlineCurvedLogarithmCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineLossBoundaryCanary Tests.OnlineLossChargesCanary Tests.OnlineCurvedCostCanary Tests.OnlineCurvedEnergyCanary

theorem open_square (t : ℕ) :
    ∃ U, IsOpen U ∧ unitInterval.carrier ⊆ U ∧ SourceLipschitzOn (constantSquare t) U 4 := by
  refine ⟨Ioo (-1:ℝ) 2,isOpen_Ioo,?_,fun x _ => ⟨_,rfl⟩,?_⟩
  · intro x hx
    change x ∈ Set.Icc (0:ℝ) 1 at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  · intro x hx y hy
    have h : |x+y| ≤ 4 := abs_le.mpr ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩
    simp only [constantSquare,squareStream,sub_zero,EReal.toReal_coe,Real.norm_eq_abs,
      NNReal.coe_ofNat,sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem one_paid : witnessR 0 1 = 1 := by
  simp [witnessR,regret,output_zero,constantSquare,squareStream]

theorem zero_comparison (T : ℕ) : (∑ t ∈ range T, (constantSquare t 0).toReal) = 0 := by
  simp [constantSquare,squareStream]

theorem no_uniform_multiple (K : ℝ) :
    K * Real.log (1+(∑ t ∈ range 1, (constantSquare t 0).toReal)) < witnessR 0 1 := by
  rw [one_paid,zero_comparison]
  norm_num

theorem zero_cost_guarantee (T : ℕ) :
    witnessR 0 T ≤ curvedLogBound 2 2 4 0 := by
  have h := problem_4_3 unitInterval 2 2 (by norm_num) (by norm_num) constantSquare
    1 observedSlope T one_feasible (fun t _ => square_is_self t)
    (fun t _ => square_modulus _ t) (square_feedback _ _ _ _) (fun t _ => square_all_nonneg t)
    4 (fun t _ => open_square t) 0 zero_feasible
  simpa only [zero_comparison,NNReal.coe_ofNat] using h

theorem unit_case (T : ℕ) (ht : 1 ≤ T) :
    witnessR 1 T ≤ (curvedLogBound 2 2 4 0 / Real.log 2 + 4^2/2)*Real.log (1+T) := by
  have hcost : (∑ t ∈ range T, (constantSquare t 1).toReal) = (T : ℝ) := by
    simp [constantSquare,squareStream]
  have h := problem_4_3_large unitInterval 2 2 (by norm_num) (by norm_num) constantSquare
    1 observedSlope T one_feasible (fun t _ => square_is_self t)
    (fun t _ => square_modulus _ t) (square_feedback _ _ _ _) (fun t _ => square_all_nonneg t)
    4 (fun t _ => open_square t) 1 one_feasible (by rw [hcost]; exact_mod_cast ht)
  simpa only [hcost,NNReal.coe_ofNat] using h

end Tests.OnlineCurvedLogarithmCanary
