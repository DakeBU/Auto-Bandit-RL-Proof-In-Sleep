import BanditRLProof.OnlineKinkSupports
import Tests.OnlineHalfSquare
import Tests.OnlineKinkCurvature
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineKinkSupportsCanary

open BanditRL.OnlineConvex Tests.OnlineHalfSquareCanary Tests.OnlineKinkCurvatureCanary

theorem slope_left :
    (-1 : ℝ) ∈ SourceSubdifferential (fun z : ℝ => ((|z|+z^2 : ℝ) : EReal)) 0 := by
  rw [kink_slopes]
  norm_num

theorem slope_right :
    (1 : ℝ) ∈ SourceSubdifferential (fun z : ℝ => ((|z|+z^2 : ℝ) : EReal)) 0 := by
  rw [kink_slopes]
  norm_num

theorem slope_middle :
    (1/2 : ℝ) ∈ SourceSubdifferential (fun z : ℝ => ((|z|+z^2 : ℝ) : EReal)) 0 := by
  rw [kink_slopes]
  norm_num

theorem slope_rejected :
    ¬ (∀ z : ℝ, z^2 + 2*z ≤ |z|+z^2) := by
  rw [kink_lower_iff]
  norm_num

theorem both_touch :
    (0:ℝ)^2 = |(0:ℝ)|+0^2 ∧ (0:ℝ)^2 + 0/2 = |(0:ℝ)|+0^2 := by norm_num

theorem left_order (x : ℝ) (hx : x < 0) : x^2 + x/2 < x^2 ∧ x^2 ≤ |x|+x^2 :=
  ⟨by linarith, (figure_4_1.1 x).1⟩

theorem right_order (x : ℝ) (hx : 0 < x) : x^2 < x^2+x/2 ∧ x^2+x/2 ≤ |x|+x^2 :=
  ⟨by linarith, (figure_4_1.1 x).2⟩

end Tests.OnlineKinkSupportsCanary
