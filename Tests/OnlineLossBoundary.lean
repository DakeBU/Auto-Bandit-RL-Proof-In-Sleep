import BanditRLProof.OnlineLossBoundary
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (unitInterval)
open BanditRL.OnlineSmallLoss
open scoped NNReal
noncomputable section
namespace Tests.OnlineLossBoundaryCanary

open BanditRL.OnlineSubgradientPolicy

theorem boundary_at_zero : lossBoundary 2 0 0 = 1 := by
  norm_num [lossBoundary]

theorem floor_at_two : ⌊lossBoundary 2 1 0⌋₊ = 2 := by
  norm_num [lossBoundary]

theorem noninteger_cut : ⌊lossBoundary 4 1 0⌋₊ = 1 := by
  rw [Nat.floor_eq_iff (by norm_num [lossBoundary] : 0 ≤ lossBoundary 4 1 0)]
  norm_num [lossBoundary]

theorem boundary_ge (M : ℝ) (h : 0 ≤ M) : 1 ≤ lossBoundary 1 0 M :=
  loss_boundary_one 1 0 zero_lt_one le_rfl M h

theorem first_late :
    (2:ℝ)^2 / (2*2*((2:ℝ)+1)) ≤ 2/(2*(1+0)) := by
  exact late_loss_charge 2 1 (by norm_num) zero_le_one 0 le_rfl 2 2 2
    (by norm_num) (by norm_num) floor_at_two.le

theorem free_round (t : ℕ) (ht : 1 ≤ t) :
    (0:ℝ)^2 / (2*2*((t:ℝ)+1)) ≤ 0/(2*(1+0)) :=
  late_loss_charge 2 0 (by norm_num) le_rfl 0 le_rfl t 0 0 le_rfl
    (by norm_num) (by simpa [boundary_at_zero] using ht)

theorem early_round (j : ℕ) (hj : j < 2) :
    (1:ℝ)^2 / (2*2*((j:ℝ)+1)) ≤ 1^2/(2*2*((j:ℝ)+1)) + 1/(2*(1+0)) := by
  have e := two_loss_charges 2 1 (by norm_num) zero_le_one 1 0 le_rfl
    j 1 1 zero_le_one (by norm_num) le_rfl
  rwa [floor_at_two,if_pos hj] at e

theorem late_round (j : ℕ) (hj : 2 ≤ j) :
    (1:ℝ)^2 / (2*2*((j:ℝ)+1)) ≤ 1/(2*(1+0)) := by
  have e := two_loss_charges 2 1 (by norm_num) zero_le_one 1 0 le_rfl
    j 1 1 zero_le_one (by norm_num) le_rfl
  rwa [floor_at_two,if_neg (not_lt.mpr hj),zero_add] at e

end Tests.OnlineLossBoundaryCanary
