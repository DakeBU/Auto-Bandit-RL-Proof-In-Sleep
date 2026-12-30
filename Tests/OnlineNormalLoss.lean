import BanditRLProof.OnlineNormalLoss

namespace Tests.OnlineNormalLossCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_vertical_smooth_continuous : Continuous verticalLoss := vertical_smooth.continuous

theorem verify_vertical_smooth_origin : ContDiffAt ℝ 2 verticalLoss 0 := vertical_smooth.contDiffAt

theorem verify_vertical_weight_origin (a : ℝ) : expWeight a (verticalLoss 0 : EReal) = 1 :=
  vertical_weight a 0 (left_mem_segment _ _ _)

theorem verify_vertical_weight_tip (a : ℝ) : expWeight a (verticalLoss (planeAxis 0) : EReal) = 1 :=
  vertical_weight a _ (right_mem_segment _ _ _)

theorem verify_vertical_exp_concave_unit :
    IsExpConcaveOn horizontalSegment (1:ℝ) (fun x => (verticalLoss x : EReal)) :=
  vertical_exp_concave (by norm_num : (0:ℝ) < 1)

theorem verify_vertical_exp_concave_double :
    IsExpConcaveOn horizontalSegment (2:ℝ) (fun x => (verticalLoss x : EReal)) :=
  vertical_exp_concave (by norm_num : (0:ℝ) < 2)

theorem verify_vertical_gradient_origin : gradient verticalLoss 0 = planeAxis 1 := congrFun vertical_gradient 0

theorem verify_vertical_gradient_tip : gradient verticalLoss (planeAxis 0) = planeAxis 1 := congrFun vertical_gradient _

end Tests.OnlineNormalLossCanary
