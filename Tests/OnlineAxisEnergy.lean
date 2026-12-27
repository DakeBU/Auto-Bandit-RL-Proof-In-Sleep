import BanditRLProof.OnlineAxisEnergy
import Mathlib.Tactic

open Set Finset
noncomputable section
namespace Tests.OnlineAxisEnergyCanary

open BanditRL.OnlineAdaGrad

abbrev Plane := EuclideanSpace ℝ Bool
def pairG (x y : ℝ) : Plane := WithLp.toLp 2 (fun b => if b then x else y)
def rowG (x y : ℝ) (_ : ℕ) := pairG x y

theorem idle (g : ℕ → Plane) (i : Bool) : axisSize g 0 i = 0 := by
  simp [axisSize]

theorem empty_axis (g : ℕ → EuclideanSpace ℝ Empty) (T : ℕ) :
    ∑ t ∈ range T, ‖g t‖^2 = 0 := by
  rw [← axis_squares]
  simp

theorem negative_input : axisSize (rowG (-4) 3) 1 true = 4 := by
  norm_num [axisSize,rowG,pairG, ← Real.sqrt_sq_eq_abs]

theorem energy_pair : ∑ t ∈ range 1, ‖rowG 3 4 t‖^2 = 25 := by
  norm_num [EuclideanSpace.real_norm_sq_eq, rowG, pairG, Fintype.sum_bool]

theorem negative_weight (g : ℕ → Plane) (T : ℕ) :
    ∑ i, (-3) * axisSize g T i ≤
      Real.sqrt (∑ _i : Bool, (-3:ℝ)^2) * Real.sqrt (∑ t ∈ range T, ‖g t‖^2) :=
  axis_weights (fun _ => -3) g T

theorem one_column :
    Real.sqrt (∑ t ∈ range 1, ‖rowG 1 0 t‖^2) = ∑ i, axisSize (rowG 1 0) 1 i := by
  norm_num [axisSize, EuclideanSpace.real_norm_sq_eq,rowG,pairG,Fintype.sum_bool]

theorem equal_columns :
    ∑ i, axisSize (rowG 1 1) 1 i =
      Real.sqrt (Fintype.card Bool : ℝ) * Real.sqrt (∑ t ∈ range 1, ‖rowG 1 1 t‖^2) := by
  norm_num [axisSize, EuclideanSpace.real_norm_sq_eq,rowG,pairG,Fintype.sum_bool,
    ← Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]

theorem one_axis (g : ℕ → EuclideanSpace ℝ Unit) (T : ℕ) :
    ∑ i, axisSize g T i = Real.sqrt (∑ t ∈ range T, ‖g t‖^2) := by
  obtain ⟨ha,hb⟩ := source_equation4_5 g T
  exact le_antisymm (by simpa using hb) ha

end Tests.OnlineAxisEnergyCanary
