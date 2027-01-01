import BanditRLProof.OnlineLogisticMinimum
import Tests.OnlineLogisticSupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace Tests.OnlineLogisticMinimumCanary

open BanditRL.OnlineTraining Tests.OnlineLogisticSupportCanary

theorem origin_risk : empirical (logisticLoss sample signs) 0 = Real.log 2 := by
  norm_num [empirical, Fin.sum_univ_two, logisticLoss]

theorem origin_minimal (x : ℝ) :
    empirical (logisticLoss sample signs) 0 ≤ empirical (logisticLoss sample signs) x := by
  have h (i : Fin 2) := origin_support i x
  have p := h 0
  have m := h 1
  have ri (a : ℝ) : inner ℝ a x = a * x := RCLike.inner_apply' a x
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, sub_zero, ri] at p m
  unfold empirical
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have b : signs 0 = 1 := by simp [signs]
  have c : signs 1 = -1 := by simp [signs]
  rw [b] at p
  rw [c] at m
  linarith

theorem squared_cost :
    (1 / (2 * Real.sqrt 4)) * ‖(2 : ℝ)‖ ^ 2 = 1 ∧
    (1 / (2 * Real.sqrt 4)) * ‖(2 : ℝ)‖ = 1/2 := by
  rw [show Real.sqrt 4 = 2 by norm_num]
  norm_num

theorem penalty_needed :
    ∃ v : ℝ, ∀ u : ℝ, empirical (logisticLoss sample (fun _ => 1)) v + (1/4) * ‖v‖ ^ 2 ≤
      empirical (logisticLoss sample (fun _ => 1)) u + (1/4) * ‖u‖ ^ 2 := by
  obtain ⟨hn,hc,_⟩ := logistic_data sample (fun _ => 1) (fun _ => Or.inr rfl)
    1 (fun _ => by simp [sample])
  exact quadratic_minimum _ hc (fun x => (hn x).le) _ (by norm_num)

end Tests.OnlineLogisticMinimumCanary
