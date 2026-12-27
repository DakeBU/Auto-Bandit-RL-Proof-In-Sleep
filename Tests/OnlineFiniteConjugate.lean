import BanditRLProof.OnlineFiniteConjugate
import Tests.OnlineCoordinateNorm
import Tests.OnlineCoordinateEndpoint
import Mathlib.Tactic

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace Tests.OnlineFiniteConjugateCanary

open BanditRL.OnlineConvex Tests.OnlineCoordinateNormCanary Tests.OnlineCoordinateEndpointCanary

def thirdConj : ℝ≥0∞ := (1 - (3:ℝ≥0∞)⁻¹)⁻¹

theorem third_relation : thirdConj⁻¹ + (3:ℝ≥0∞)⁻¹ = 1 := by
  unfold thirdConj
  rw [inv_inv, tsub_add_cancel_of_le]
  exact ENNReal.inv_le_one.mpr (by norm_num)

theorem third_finite : thirdConj ≠ ∞ := by
  unfold thirdConj
  rw [Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le]
  exact not_le.mpr (ENNReal.inv_lt_one.mpr (by norm_num))

theorem third_real : thirdConj.toReal = 3/2 := by
  unfold thirdConj
  rw [ENNReal.toReal_inv, ENNReal.toReal_sub_of_le
    (ENNReal.inv_le_one.mpr (by norm_num)) ENNReal.one_ne_top, ENNReal.toReal_inv]
  norm_num

theorem finite_cap (x : Plane) :
    inner ℝ sample x ≤ coordLp 3 sample * coordLp thirdConj x :=
  finite_conjugate_bound _ _ third_relation third_finite (by norm_num) sample x

theorem finite_attainment (u : Plane) :
    ∃ x : Plane, coordLp thirdConj x ≤ 1 ∧ inner ℝ u x = coordLp 3 u :=
  finite_conjugate_witness _ _ third_relation third_finite (by norm_num) u

theorem finite_unit (u : Plane) (hu : coordLp 3 u = 1) :
    ∃ x : Plane, coordLp thirdConj x = 1 ∧ inner ℝ u x = 1 :=
  finite_conjugate_unit _ _ third_relation third_finite (by norm_num) u hu

theorem finite_zero : ∃ x : Plane, coordLp thirdConj x ≤ 1 ∧ inner ℝ (0:Plane) x = 0 := by
  obtain ⟨x,hx,_⟩ := finite_attainment 0
  exact ⟨x,hx,inner_zero_left _⟩

end Tests.OnlineFiniteConjugateCanary
