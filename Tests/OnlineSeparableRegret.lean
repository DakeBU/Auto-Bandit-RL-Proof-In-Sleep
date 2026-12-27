import BanditRLProof.OnlineSeparableRegret
import Tests.OnlineSmoothSelf
import Tests.OnlineSquareMargin
import Tests.OnlineMarginSmooth
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineSeparableRegretCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSmoothSelfCanary Tests.OnlineSquareMarginCanary Tests.OnlineMarginSmoothCanary

open Tests.OnlinePlayedEnergyCanary

def unitSeq (_ : ℕ) : ℝ := 1
def firstSlope : SupportPolicy (E := ℝ) := fun _ _ _ _ => -2

theorem negative_sign : squareMargin ((-1:ℝ) • (1:ℝ)) 1 = 4 := by
  rw [labeled_square]
  norm_num

theorem arbitrary_label_fails : ¬ ‖(2:ℝ) • (1:ℝ)‖ ≤ 1 := by norm_num

theorem legal_start :
    LegalFeedback interval (Real.sqrt 2 / 2) 1 (squareLoss unitSeq unitSeq) 0 firstSlope 1 := by
  intro t ht
  obtain rfl : t = 0 := by omega
  change (-2:ℝ) ∈ SourceSubdifferential (fun x : ℝ => (squareMargin ((1:ℝ) • (1:ℝ)) x : EReal)) 0
  rw [one_smul, theorem_2_22_gradient _ ((convexExtended_coe_iff _).mpr (square_margin_convex 1))
    0 ⟨_,rfl⟩ _ Filter.EventuallyEq.rfl (square_margin_gradient _ _).differentiableAt,
    mem_singleton_iff, (square_margin_gradient _ _).gradient]
  norm_num

theorem first_regret :
    regret interval (Real.sqrt 2 / 2) 1 (squareLoss unitSeq unitSeq) 0 firstSlope 1 1 = 1 := by
  rw [regret, Finset.sum_range_one]
  change (squareLoss unitSeq unitSeq 0 0).toReal - _ = _
  norm_num [squareLoss, unitSeq, squareMargin, sourceHinge]

theorem one_step :
    output interval (Real.sqrt 2 / 2) 1 (squareLoss unitSeq unitSeq) 0 firstSlope 1 =
      Real.sqrt 2 / 2 := by
  rw [output_succ, if_neg (by change (-2:ℝ) ≠ 0; norm_num)]
  change BanditRL.OnlineGradientDescent.project interval
    ((0:ℝ) - (Real.sqrt 2 / 2 * 1 / Real.sqrt (0 + ‖(-2:ℝ)‖^2)) • (-2:ℝ)) = _
  have hr : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [Real.sqrt_sq, Real.sqrt_div, show Real.sqrt 4 = 2 by norm_num]
  apply BanditRL.OnlineGradientDescent.project_eq_of_variational
  · change 0 ≤ Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 ≤ 1
    exact ⟨by positivity, by linarith⟩
  · intro w _
    simp

theorem single_round_bound :
    regret interval (Real.sqrt 2 / 2) 1 (squareLoss unitSeq unitSeq) 0 firstSlope 1 1 ≤ 8 := by
  have h := example_4_31 interval 1 zero_le_one size_ok unitSeq unitSeq 1 1
    (by simp [unitSeq]) (by simp [unitSeq]) 0 zero_in firstSlope legal_start 1 one_in
    (by simp [unitSeq])
  norm_num at h
  exact h

theorem empty_run :
    regret interval (Real.sqrt 2 / 2) 1 (squareLoss unitSeq unitSeq) 0 firstSlope 1 0 ≤ 8 := by
  have h := example_4_31 interval 1 zero_le_one size_ok unitSeq unitSeq (-1) 0
    (by simp) (by simp) 0 zero_in firstSlope (by simp [LegalFeedback]) 1 one_in (by simp)
  norm_num at h
  exact h

end Tests.OnlineSeparableRegretCanary
