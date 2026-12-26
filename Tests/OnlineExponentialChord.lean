import BanditRLProof.OnlineExponentialChord
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace Tests.OnlineExponentialChordCanary

open BanditRL.OnlineDeviation

theorem right_chord (t : ℝ) :
    Real.exp (t * 2) = Real.cosh (t * 2) + Real.sinh (t * 2) / 2 * 2 := by
  rw [← Real.cosh_add_sinh]
  ring

theorem left_chord (t : ℝ) :
    Real.exp (t * (-2)) = Real.cosh (t * 2) + Real.sinh (t * 2) / 2 * (-2) := by
  rw [mul_neg, ← Real.cosh_sub_sinh]
  ring

theorem interior_at_negative_t :
    Real.exp (-3 * (1/2)) ≤ Real.cosh (-3 * 2) + Real.sinh (-3 * 2) / 2 * (1/2) :=
  exp_chord 2 (1/2) (-3) (by norm_num) (by norm_num)

end Tests.OnlineExponentialChordCanary
