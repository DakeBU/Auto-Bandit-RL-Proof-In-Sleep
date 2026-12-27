import BanditRLProof.OnlineBoxPath
import Mathlib.Tactic

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace Tests.OnlineBoxPathCanary

open BanditRL.OnlineAdaGrad

abbrev Line := EuclideanSpace ℝ Unit
def level (v : ℝ) : Line := WithLp.toLp 2 (fun _ => v)
def low (_ : Unit) : ℝ := 0
def high (_ : Unit) : ℝ := 1
def signal (c : ℝ) (j : ℕ) : Line := if j = 0 then level 1 else level (-c)

theorem midpoint (i : Unit) : level (1/2) i ∈ Icc (low i) (high i) := by
  change (1:ℝ)/2 ∈ Set.Icc (0:ℝ) 1
  norm_num

theorem zero_history : boxPath low high (level (1/2)) (signal 2) 0 = level (1/2) := rfl

theorem active_now : 0 < ∑ j ∈ range (0+1), (signal 2 j ())^2 := by
  apply axis_energy_positive (fun j => signal 2 j ()) 0
  change (1:ℝ) ≠ 0
  exact one_ne_zero

theorem first_clip (c : ℝ) : boxPath low high (level (1/2)) (signal c) 1 () = 0 := by
  have h : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  rw [algorithm_4_1_step]
  norm_num [boxPath,signal,level,axisRate,low,high]
  linarith

theorem late_zero : boxPath low high (level (1/2)) (signal 0) 2 () = 0 := by
  rw [algorithm_4_1_step,if_pos (show signal 0 1 () = 0 by simp [signal,level])]
  exact first_clip 0

theorem first_output_common (c d : ℝ) :
    boxPath low high (level (1/2)) (signal c) 1 = boxPath low high (level (1/2)) (signal d) 1 := by
  apply box_path_prefix
  intro j hj
  have : j = 0 := by omega
  simp [signal,this]

theorem width_zero (g : ℕ → Line) (t : ℕ) :
    boxPath low low 0 g t () = 0 := by
  have h := box_path_feasible low low 0 g (by simp [low]) t ()
  exact le_antisymm h.2 h.1

end Tests.OnlineBoxPathCanary
