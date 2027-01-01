import BanditRLProof.OnlineCoordinateNorm
import Mathlib.Tactic

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Tests.OnlineCoordinateNormCanary

open BanditRL.OnlineConvex

abbrev Plane := EuclideanSpace ℝ Bool
def pairV (a b : ℝ) : Plane := WithLp.toLp 2 (fun i => if i then b else a)
def sample : Plane := pairV (-3) 1

theorem norm_endpoints :
    normLaw (coordLp (ι := Bool) 1) ∧ normLaw (coordLp (ι := Bool) ∞) :=
  ⟨coordinate_norm_law _ le_rfl, coordinate_norm_law _ le_top⟩

theorem norm_two (u : Plane) : coordLp 2 u = ‖u‖ := rfl

theorem norm_three (u : Plane) :
    coordLp 3 u = (∑ i, |u i| ^ (3:ℝ)) ^ (1 / (3:ℝ)) := by
  simpa using coordinate_norm_formula 3 (by norm_num) (by norm_num) u

theorem signed_sum : coordLp 1 sample = 4 := by
  rw [coordinate_one]
  norm_num [sample,pairV]

theorem signed_max : coordLp ∞ sample = 3 := by
  apply (coordinate_maximum sample).unique
  refine ⟨⟨false,?_⟩,?_⟩
  · norm_num [sample,pairV]
  · rintro _ ⟨i,rfl⟩
    cases i <;> norm_num [sample,pairV]

theorem zero_dimension (p : ℝ≥0∞) (hp : 1 ≤ p) (u : EuclideanSpace ℝ Empty) :
    coordLp p u = 0 := by
  apply ((coordinate_norm_law p hp).2.1 u).mpr
  ext i
  exact i.elim

end Tests.OnlineCoordinateNormCanary
