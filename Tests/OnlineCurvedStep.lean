import BanditRLProof.OnlineCurvedStep
import BanditRLProof.OnlineGuessingOGD
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace Tests.OnlineCurvedStepCanary

open BanditRL.OnlineSubgradientPolicy

def board := BanditRL.OnlineGradientDescent.unitInterval
def sqCost (x : ℝ) : EReal := ((x^2 : ℝ) : EReal)

theorem scalar_inner (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' _ _

theorem sq_support (x : ℝ) : 2*x ∈ SourceSubdifferential sqCost x := by
  intro y
  simp only [sqCost,← EReal.coe_add,EReal.coe_le_coe_iff,scalar_inner]
  nlinarith [sq_nonneg (x-y)]

theorem sq_valid : BanditRL.OnlineSubgradientDescent.SubdifferentiableOn board sqCost :=
  ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,fun x _ => ⟨_,sq_support x⟩⟩

theorem sq_curvature : curvature sqCost board.carrier 2 := by
  refine ⟨board.convex,?_⟩
  intro x hx y hy a ha hb
  simp only [sqCost,smul_eq_mul,Real.norm_eq_abs,sq_abs,← EReal.coe_mul,
    ← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

theorem gap_equality :
    (sqCost 1).toReal - (sqCost 0).toReal =
      inner ℝ (2*1 : ℝ) (1-0) - (2:ℝ)/2 * ‖(1:ℝ)-0‖^2 := by
  norm_num [sqCost,scalar_inner]

theorem gap_certificate :
    (sqCost 1).toReal - (sqCost 0).toReal ≤
      inner ℝ (2*1 : ℝ) (1-0) - (2:ℝ)/2 * ‖(1:ℝ)-0‖^2 := by
  exact curvature_gap board sqCost sq_valid 2 (by norm_num) sq_curvature
    1 ⟨by norm_num,le_rfl⟩ _ (sq_support 1) 0 ⟨le_rfl,by norm_num⟩

theorem prefix_two : 0 < ∑ i ∈ range (1+1), (if i = 0 then (2:ℝ) else 3) := by
  apply prefix_positive (fun i => if i = 0 then 2 else 3)
  intro i _
  split <;> norm_num

theorem second_cost : curvedStep (fun i => if i = 0 then 2 else 3) 1 = 1/5 := by
  norm_num [curvedStep,Finset.sum_range_succ]

theorem double_step (t : ℕ) : curvedStep (fun _ => 2) t = ((t+1:ℝ)*2)⁻¹ :=
  constant_step 2 t

theorem first_charge :
    (sqCost 1).toReal - (sqCost 0).toReal ≤
      0 * ‖(1:ℝ)-0‖^2 / 2 - (0+2) *
        ‖BanditRL.OnlineGradientDescent.project board
          ((1:ℝ) - ((0:ℝ)+2)⁻¹ • (2*1:ℝ)) - 0‖^2 / 2 +
      ‖(2*1:ℝ)‖^2 / (0+2) / 2 :=
  potential_step board sqCost sq_valid 2 (by norm_num) sq_curvature 0
    le_rfl 1 ⟨by norm_num,le_rfl⟩ _ (sq_support 1) 0 ⟨le_rfl,by norm_num⟩

end Tests.OnlineCurvedStepCanary
