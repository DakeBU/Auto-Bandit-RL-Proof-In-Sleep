import BanditRLProof.OnlinePowerContact

namespace Tests.OnlinePowerContactCanary

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex
open scoped ENNReal

local notation "CoordPlane" => EuclideanSpace ℝ (Fin 2)
local notation "AxisA" => (WithLp.toLp 2 ![1,0] : CoordPlane)
local notation "AxisB" => (WithLp.toLp 2 ![0,1] : CoordPlane)

theorem axes_one :
    coordLp 1 AxisA = 1 ∧ coordLp 1 AxisB = 1 ∧ coordLp 1 (AxisA-AxisB) = 2 ∧
    coordLp 1 ((1/2:ℝ) • AxisA + (1/2:ℝ) • AxisB) = 1 := by
  simp only [coordinate_one,Fin.sum_univ_two]
  norm_num

theorem signed_endpoint (z : CoordPlane) :
    2 * inner ℝ z (AxisA-AxisB) ≤ 4 + coordLp ⊤ z ^ 2 := by
  have h := coord_square_pairing 1 ⊤ (by simp) (AxisA-AxisB) z
  rw [axes_one.2.2.1] at h
  norm_num at h
  exact h

theorem negative_contact :
    ∃ z : CoordPlane, 2 * inner ℝ z (AxisB-AxisA) = 4 + coordLp ⊤ z ^ 2 := by
  have h := coord_square_contact 1 ⊤ (by simp) (AxisB-AxisA)
  have hn : coordLp 1 (AxisB-AxisA) = 2 := by
    rw [coordinate_one,Fin.sum_univ_two]
    norm_num
  rw [hn] at h
  norm_num at h
  exact h

theorem empty_contact :
    ∃ z : EuclideanSpace ℝ (Fin 0), 2 * inner ℝ z 0 = coordLp 1 z ^ 2 := by
  have hn := ((coordinate_norm_law (ι := Fin 0) ⊤ le_top).2.1 0).mpr rfl
  simpa only [hn,zero_pow (by decide : (2:ℕ) ≠ 0),zero_add] using
    (coord_square_contact ⊤ 1 (by simp) (0 : EuclideanSpace ℝ (Fin 0)))

theorem exact_two_shift (x h : CoordPlane) :
    ‖x+h‖ ^ 2 ≤ ‖x‖ ^ 2 + 2 * inner ℝ h x + ‖h‖ ^ 2 := by
  have hc : (ENNReal.ofReal 2)⁻¹ + (ENNReal.ofReal 2)⁻¹ = 1 := by
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hy : 2 * inner ℝ x x = coordLp (ENNReal.ofReal 2) x ^ 2 +
      coordLp (ENNReal.ofReal 2) x ^ 2 := by
    rw [real_inner_self_eq_norm_sq,ENNReal.ofReal_ofNat]
    change 2 * ‖x‖ ^ 2 = ‖x‖ ^ 2 + ‖x‖ ^ 2
    ring
  have ht := coord_contact_upper _ (by norm_num : (2:ℝ) ≤ 2) hc x x hy h
  norm_num at ht
  exact ht

end Tests.OnlinePowerContactCanary
