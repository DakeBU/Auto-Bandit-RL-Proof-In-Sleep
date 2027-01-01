import BanditRLProof.OnlineTiltChord
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineDeviation BanditRL.OnlineOrigin
noncomputable section
namespace Tests.OnlineTiltChordCanary

open BanditRL.OnlineLower

theorem plus_two (s : ℝ) :
    tiltLevel 2 3 1 1 (s+2) + 2*tiltAction 2 3 1 0 s ≤ tiltLevel 2 3 1 0 s :=
  tilt_step 2 3 1 (by norm_num) (by norm_num) 0 s 2 (by norm_num)

theorem minus_two (s : ℝ) :
    tiltLevel 2 1 (-3) 5 (s+ -2) + (-2)*tiltAction 2 1 (-3) 4 s ≤ tiltLevel 2 1 (-3) 4 s :=
  tilt_step 2 1 (-3) (by norm_num) (by norm_num) 4 s (-2) (by norm_num)

theorem flat (s : ℝ) (t : ℕ) : tiltAction 2 1 0 t s = 0 := by
  simp [tiltAction]

theorem vanishing (a s : ℝ) (t : ℕ) : tiltAction 3 0 a t s = 0 := by
  simp [tiltAction,tiltLevel]

theorem sign_switch (s : ℝ) (t : ℕ) :
    tiltAction 1 4 (-2) t (-s) = -tiltAction 1 4 2 t s := by
  unfold tiltAction tiltLevel
  simp only [neg_mul, mul_neg, neg_neg, neg_sq, Real.sinh_neg]
  ring

end Tests.OnlineTiltChordCanary
