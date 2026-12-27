import BanditRLProof.OnlineConjugateDual
import Tests.OnlineCoordinateNorm
import Tests.OnlineCoordinateEndpoint
import Tests.OnlineFiniteConjugate
import Mathlib.Tactic

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Tests.OnlineConjugateDualCanary

open BanditRL.OnlineConvex Tests.OnlineCoordinateNormCanary Tests.OnlineCoordinateEndpointCanary Tests.OnlineFiniteConjugateCanary

theorem endpoint_one_dual : dualSize (coordLp 1) sample = 3 :=
  (source_example4_18 1 ∞ (by simp) sample).1.trans signed_max

theorem endpoint_top_dual : dualSize (coordLp ∞) sample = 4 :=
  (source_example4_18 ∞ 1 (by simp) sample).1.trans signed_sum

theorem third_dual (u : Plane) : dualSize (coordLp thirdConj) u = coordLp 3 u :=
  (source_example4_18 _ _ third_relation u).1

theorem third_max (u : Plane) :
    IsGreatest ((fun x => inner ℝ u x) '' {x | coordLp thirdConj x ≤ 1}) (coordLp 3 u) :=
  (source_example4_18 _ _ third_relation u).2

theorem two_agrees (u : Plane) : dualSize (coordLp 2) u = ‖u‖ :=
  (source_example4_18 2 2 (ENNReal.HolderConjugate.inv_add_inv_eq_one 2 2) u).1

theorem empty_max (u : EuclideanSpace ℝ Empty) :
    IsGreatest ((fun x => inner ℝ u x) '' {x | coordLp 1 x ≤ 1}) 0 := by
  have h := (source_example4_18 1 ∞ (by simp) u).2
  rwa [zero_dimension ∞ le_top u] at h

theorem singleton_endpoint (u : EuclideanSpace ℝ Unit) :
    dualSize (coordLp 1) u = |u ()| := by
  obtain ⟨i,hi⟩ := (coordinate_maximum u).1
  cases i
  exact (source_example4_18 1 ∞ (by simp) u).1.trans hi.symm

end Tests.OnlineConjugateDualCanary
