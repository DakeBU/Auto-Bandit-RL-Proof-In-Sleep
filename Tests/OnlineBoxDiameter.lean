import BanditRLProof.OnlineBoxDiameter
import Tests.OnlineAxisEnergy
import Mathlib.Tactic

open Set Finset
noncomputable section
namespace Tests.OnlineBoxDiameterCanary

open BanditRL.OnlineAdaGrad Tests.OnlineAxisEnergyCanary

theorem ordered_sides (i : Bool) : (0:ℝ) ≤ pairG 3 4 i := by
  cases i <;> norm_num [pairG]

theorem corner_distance :
    IsGreatest {z : ℝ | ∃ x y : Plane,
       (∀ i, x i ∈ Icc 0 (pairG 3 4 i)) ∧ (∀ i, y i ∈ Icc 0 (pairG 3 4 i)) ∧ z = ‖x-y‖} 5 := by
  have h : Real.sqrt (∑ i, (pairG 3 4 i - 0)^2) = 5 := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by norm_num)).mpr
    norm_num [Fintype.sum_bool,pairG]
  rw [← h]
  exact box_euclidean_diameter (fun _ => 0) _ ordered_sides

theorem skinny : (∑ i, pairG 3 4 i * axisSize (rowG 1 0) 1 i) = 3 := by
  norm_num [Fintype.sum_bool,pairG,axisSize,rowG]

theorem collapsed (g : ℕ → Plane) (T : ℕ) :
    (∑ i, (0:ℝ) * axisSize g T i) ≤ 0 := by
  exact (cube_width_estimate 0 (by norm_num) g T).2.trans_eq (by ring)

theorem unequal_bound (g : ℕ → Plane) (T : ℕ) :
    ∑ i, pairG 3 4 i * axisSize g T i ≤ 5 * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  obtain ⟨D,hD,h⟩ := box_width_estimate (fun _ => 0) (pairG 3 4) ordered_sides g T
  have eq := hD.unique corner_distance
  simpa only [eq,sub_zero] using h

theorem positive_cube (g : ℕ → Plane) (T : ℕ) :
    ∑ i, (2:ℝ) * axisSize g T i ≤
      Real.sqrt 2 * 2 * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  simpa using (cube_width_estimate 2 (by norm_num) g T).2

end Tests.OnlineBoxDiameterCanary
