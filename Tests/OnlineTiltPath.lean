import BanditRLProof.OnlineTiltPath
import Tests.OnlineTiltChord
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineDeviation BanditRL.OnlineOrigin
noncomputable section
namespace Tests.OnlineTiltPathCanary

open BanditRL.OnlineLower Tests.OnlineTiltChordCanary

theorem prefix_two (g : ℕ → ℝ) :
    linearRun (tiltSide 2 3 1) g 2 = tiltAction 2 3 1 2 (g 0 + g 1) := by
  simpa [sum_range_succ] using tilt_play 2 3 1 g 2

theorem ignores_third (g h : ℕ → ℝ) (h₀ : g 0 = h 0) (h₁ : g 1 = h 1) :
    linearRun (tiltSide 2 3 1) g 2 = linearRun (tiltSide 2 3 1) h 2 := by
  rw [prefix_two,prefix_two,h₀,h₁]

theorem initial_signed (g : ℕ → ℝ) :
    linearCost (tiltSide 1 2 (-3)) g 0 0 + tiltLevel 1 2 (-3) 0 0 ≤ 2 := by
  simpa using tilt_origin 1 2 (-3) (by norm_num) (by norm_num) g 0 (by simp)

theorem surplus_nonpositive (a : ℝ) (T : ℕ) :
    tiltLevel 1 1 a T 4 ≤ tiltLevel 1 1 a T (-4) + tiltLevel 1 1 (-a) T (-4) := by
  simpa using tilt_dominates 1 2 a (by norm_num) T (-4)

theorem positive_prefix (T : ℕ) :
    linearCost (tiltSide 1 2 1) (fun _ => 1) 0 T + tiltLevel 1 2 1 T T ≤ 2 := by
  simpa using tilt_origin 1 2 1 (by norm_num) (by norm_num) (fun _ => 1) T (by simp)

end Tests.OnlineTiltPathCanary
