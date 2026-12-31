import BanditRLProof.OnlinePowerSupport
import Tests.OnlinePowerContact

namespace Tests.OnlinePowerSupportCanary

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex
open scoped ENNReal
open Tests.OnlinePowerContactCanary

local notation "SupportPlane" => EuclideanSpace ℝ (Fin 2)
local notation "LeftAxis" => (WithLp.toLp 2 ![1,0] : SupportPlane)
local notation "RightAxis" => (WithLp.toLp 2 ![0,1] : SupportPlane)

theorem conjugate_three :
    (ENNReal.ofReal (3/2))⁻¹ + (ENNReal.ofReal 3)⁻¹ = 1 := by
  obtain ⟨q,_,h,e⟩ := coord_conjugate_rate (by norm_num : (1:ℝ) < 3/2) (by norm_num)
  have : q = 3 := by linarith
  rwa [this] at h

theorem support_at_negative :
    ∃ z : SupportPlane, ∀ y : SupportPlane,
      2 + inner ℝ z (y-(RightAxis-LeftAxis)) ≤ coordLp 1 y ^ 2 / 2 := by
  obtain ⟨z,h⟩ := coord_square_support (le_refl (1:ℝ)) (by norm_num) (RightAxis-LeftAxis)
  have hn : coordLp 1 (RightAxis-LeftAxis) = 2 := by
    rw [coordinate_one,Fin.sum_univ_two]
    norm_num
  refine ⟨z,fun y => ?_⟩
  specialize h y
  norm_num [hn] at h
  exact h

theorem fractional_contact (x : SupportPlane) :
    ∃ z : SupportPlane,
      3/4 * coordLp (ENNReal.ofReal (3/2)) x ^ 2 ≤ inner ℝ z x := by
  obtain ⟨z,h⟩ := coord_square_support (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num) x
  refine ⟨z,?_⟩
  specialize h 0
  have law := coordinate_norm_law (ι := Fin 2) (ENNReal.ofReal (3/2))
    (ENNReal.one_le_ofReal.mpr (by norm_num))
  rw [(law.2.1 _).mpr rfl,zero_sub,inner_neg_right,
    ← neg_one_smul ℝ x,law.2.2.1,abs_neg,abs_one] at h
  linarith only [h]

theorem midpoint_endpoint :
    coordLp 1 ((1/2:ℝ) • LeftAxis + (1/2:ℝ) • RightAxis) ^ 2 / 2 ≤
      (1/2) * (coordLp 1 LeftAxis ^ 2 / 2) + (1/2) * (coordLp 1 RightAxis ^ 2 / 2) := by
  have h := coord_square_chord (le_refl (1:ℝ)) (by norm_num) LeftAxis RightAxis (1/2)
    (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem midpoint_obstruction (r : ℝ) (hr : 0 < r) :
    (1/2) * (coordLp 1 LeftAxis ^ 2 / 2) + (1/2) * (coordLp 1 RightAxis ^ 2 / 2) -
      r/2 * (1/2) * (1/2) * coordLp 1 (LeftAxis-RightAxis) ^ 2 <
      coordLp 1 ((1/2:ℝ) • LeftAxis + (1/2:ℝ) • RightAxis) ^ 2 / 2 := by
  rw [axes_one.1,axes_one.2.1,axes_one.2.2.1,axes_one.2.2.2]
  linarith

theorem fractional_midpoint (x y : SupportPlane) :
    coordLp (ENNReal.ofReal (3/2)) ((1/2:ℝ) • x + (1/2:ℝ) • y) ^ 2 / 2 ≤
      coordLp (ENNReal.ofReal (3/2)) x ^ 2 / 4 +
      coordLp (ENNReal.ofReal (3/2)) y ^ 2 / 4 -
      coordLp (ENNReal.ofReal (3/2)) (x-y) ^ 2 / 16 := by
  have h := coord_square_chord (by norm_num : (1:ℝ) ≤ 3/2) (by norm_num) x y (1/2)
    (by norm_num) (by norm_num)
  rw [show (1:ℝ)-1/2=1/2 by norm_num] at h
  linarith only [h]

end Tests.OnlinePowerSupportCanary
