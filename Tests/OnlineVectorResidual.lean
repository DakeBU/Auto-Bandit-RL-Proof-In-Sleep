import BanditRLProof.OnlineVectorResidual
import Tests.OnlineVectorSquare
import Tests.OnlineVectorDescent
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (project)
noncomputable section
namespace Tests.OnlineVectorResidualCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineVectorSquareCanary Tests.OnlineVectorDescentCanary

abbrev paid (T : ℕ) := regret seg guessSchedule (vectorSquare farTarget) 0 canonicalPolicy 0 T

theorem residual_cost (T : ℕ) :
    paid T ≤ ∑ t ∈ range T, ‖chosen farTarget t - farTarget t‖^2 / ((t:ℝ)+1) :=
  vector_square_regret _ _ _ valid_start _ _ (legal_far T) _ valid_start

theorem realized_two : paid 2 ≤ 12 := by
  have e := residual_cost 2
  have h : chosen farTarget 0 = 0 := rfl
  rw [sum_range_succ, sum_range_succ, sum_range_zero, h, full_projection] at e
  norm_num [farTarget] at e
  exact e

theorem outside_log :
    paid 2 ≤ 4^2 * (1 + Real.log 2) := by
  have e := vector_square_bounded seg farTarget 0 valid_start _ 2 (legal_far 2) 4
    (fun t ht => by
      change ‖chosen farTarget t - farTarget t‖ ≤ 4
      interval_cases t
      · change ‖(0:ℝ)-2‖ ≤ 4
        norm_num
      · rw [full_projection]
        norm_num [farTarget]) 0 valid_start
  simpa [paid] using e

theorem vacuous_radius :
    paid 0 ≤ (-3:ℝ)^2 * (1 + Real.log 0) := by
  simpa only [Nat.cast_zero] using vector_square_bounded seg farTarget 0 valid_start
    _ 0 (legal_far 0) (-3) (by simp) 0 valid_start

theorem every_round (t : ℕ) : curvature (vectorSquare farTarget t) seg.carrier 2 :=
  ((problem_4_2 seg farTarget 0 valid_start 0 0 valid_start).1 t).2

theorem zero_cost :
    paid 0 ≤ ∑ t ∈ range 0, ‖chosen farTarget t - farTarget t‖^2 / ((t:ℝ)+1) :=
  (problem_4_2 seg farTarget 0 valid_start 0 0 valid_start).2.2

theorem terminal_state (t : ℕ) :
    chosen farTarget (t+1) = project seg (chosen farTarget t +
      (1 / ((t:ℝ)+1)) • (farTarget t - chosen farTarget t)) :=
  (problem_4_2 seg farTarget 0 valid_start (t+1) 0 valid_start).2.1 t (Nat.lt_succ_self _)

end Tests.OnlineVectorResidualCanary
