import BanditRLProof.OnlineTiltRegret
import Tests.OnlineTiltChord
import Tests.OnlineTiltPath
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineDeviation BanditRL.OnlineOrigin
noncomputable section
namespace Tests.OnlineTiltRegretCanary

open BanditRL.OnlineLower Tests.OnlineTiltChordCanary Tests.OnlineTiltPathCanary

theorem pair_zero_capital (g : ℕ → ℝ) (n : ℕ) (hg : ∀ t < n, ‖g t‖ ≤ 1) :
    linearCost (tiltPair 1 0 (-1)) g 0 n ≤ 0 :=
  tilt_safe 1 0 (-1) (by norm_num) le_rfl g n hg

theorem pair_flat (g : ℕ → ℝ) (n : ℕ) :
    linearRun (tiltPair 3 1 0) g n = 0 := by
  simp [linearRun,tiltPair,pair,tiltSide,tiltAction]

theorem negative_path (T : ℕ) :
    linearCost (tiltPair 1 2 1) (fun _ => -1) 0 T + tiltLevel 1 1 1 T T ≤ 2 := by
  simpa using tilt_paid 1 2 1 (by norm_num) (by norm_num) (fun _ => -1) T (by simp)

theorem tangent_at_one (s : ℝ) :
    s - tiltLevel 1 1 1 0 s ≤ -1 := by
  simpa using tilt_tangent 1 2 1 1 (by norm_num) (by norm_num) (by norm_num) 0 s

theorem two_comparators (g : ℕ → ℝ) (n : ℕ) (hg : ∀ t < n, ‖g t‖ ≤ 1) :
    ∀ u : ℝ, |u| = 1 →
      linearCost (tiltPair 1 2 1) g u n ≤ 2 + ((n : ℝ)/2 - 1) := by
  intro u hu
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have hx := tilt_regret 1 2 1 (by norm_num) (by norm_num) (by norm_num) g n hg u hn
  norm_num [hu] at hx
  linarith

theorem comparator_empty (g : ℕ → ℝ) :
    linearCost (tiltPair 1 2 1) g (-1) 0 ≤ 1 := by
  have hx := tilt_regret 1 2 1 (by norm_num) (by norm_num) (by norm_num) g 0 (by simp) (-1) (by norm_num)
  norm_num at hx
  exact hx

end Tests.OnlineTiltRegretCanary
