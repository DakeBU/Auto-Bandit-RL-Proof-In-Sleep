import BanditRLProof.OnlineCoordinateEndpoint
import Tests.OnlineCoordinateNorm
import Mathlib.Tactic

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Tests.OnlineCoordinateEndpointCanary

open BanditRL.OnlineConvex Tests.OnlineCoordinateNormCanary

theorem good_sign : inner ℝ sample (pairV (-1) 0) = 3 := by
  erw [EuclideanSpace.inner_eq_star_dotProduct sample (pairV (-1) 0)]
  norm_num [sample, pairV, dotProduct]

theorem reversed_sign : inner ℝ sample (pairV 1 0) = -3 := by
  erw [EuclideanSpace.inner_eq_star_dotProduct sample (pairV 1 0)]
  norm_num [sample, pairV, dotProduct]

theorem sample_cap (x : Plane) : inner ℝ sample x ≤ 3 * coordLp 1 x := by
  rw [← signed_max]
  exact coordinate_endpoint_bound _ _

theorem sample_one : ∃ x : Plane, coordLp 1 x ≤ 1 ∧ inner ℝ sample x = 3 := by
  rw [← signed_max]
  exact coordinate_one_witness _

theorem sample_top : ∃ x : Plane, coordLp ∞ x ≤ 1 ∧ inner ℝ sample x = 4 := by
  rw [← signed_sum]
  exact coordinate_top_witness _

theorem zero_one :
    ∃ x : Plane, coordLp 1 x ≤ 1 ∧ inner ℝ (0:Plane) x = 0 := by
  obtain ⟨x,hx,_⟩ := coordinate_one_witness (0:Plane)
  exact ⟨x,hx,inner_zero_left _⟩

theorem zero_top :
    ∃ x : EuclideanSpace ℝ Empty, coordLp ∞ x ≤ 1 ∧ inner ℝ 0 x = 0 := by
  obtain ⟨x,hx,_⟩ := coordinate_top_witness (0:EuclideanSpace ℝ Empty)
  exact ⟨x,hx,inner_zero_left _⟩

end Tests.OnlineCoordinateEndpointCanary
