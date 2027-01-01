import BanditRLProof.OnlineNormalSegment

namespace Tests.OnlineNormalSegmentCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_plane_axis_inner_first (x : (EuclideanSpace ℝ (Fin 2))) : inner ℝ (planeAxis 0) x = x 0 := plane_axis_inner 0 x

theorem verify_plane_axis_inner_second (x : (EuclideanSpace ℝ (Fin 2))) : inner ℝ (planeAxis 1) x = x 1 := plane_axis_inner 1 x

theorem verify_vertical_unit_positive : 0 < verticalLoss (planeAxis 1) := by
  rw [vertical_unit]
  norm_num

theorem verify_vertical_unit_square : (verticalLoss (planeAxis 1))^2 = 1 := by
  rw [vertical_unit, one_pow]

theorem verify_vertical_vanishes_origin : verticalLoss 0 = 0 := vertical_vanishes _ (left_mem_segment _ _ _)

theorem verify_vertical_vanishes_tip : verticalLoss (planeAxis 0) = 0 := vertical_vanishes _ (right_mem_segment _ _ _)

theorem verify_horizontal_geometry_subset : horizontalSegment ⊂ Set.univ := horizontal_geometry.2.1

theorem verify_horizontal_geometry_endpoints : ∃ x ∈ horizontalSegment, ∃ y ∈ horizontalSegment, x ≠ y :=
  ⟨0,horizontal_geometry.2.2.1,planeAxis 0,horizontal_geometry.2.2.2.1,horizontal_geometry.2.2.2.2⟩

end Tests.OnlineNormalSegmentCanary
