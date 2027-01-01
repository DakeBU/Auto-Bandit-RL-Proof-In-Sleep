import BanditRLProof.OnlineVectorDescent
import Tests.OnlineVectorSquare
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (project)
noncomputable section
namespace Tests.OnlineVectorDescentCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineVectorSquareCanary

abbrev seg := BanditRL.OnlineGradientDescent.unitInterval
abbrev farTarget : ℕ → ℝ := fun t => if t = 0 then 2 else -3
abbrev chosen (z : ℕ → ℝ) := output seg guessSchedule (vectorSquare z) 0 canonicalPolicy

theorem outside_supports (t : ℕ) :
    BanditRL.OnlineSubgradientDescent.SubdifferentiableOn seg (vectorSquare farTarget t) :=
  vector_square_available _ _ _

theorem zero_dim_supports (V : Domain (E := EuclideanSpace ℝ (Fin 0))) (t : ℕ) :
    BanditRL.OnlineSubgradientDescent.SubdifferentiableOn V (vectorSquare 0 t) :=
  vector_square_available _ _ _

theorem valid_start : (0:ℝ) ∈ seg.carrier := by
  change (0:ℝ) ∈ Icc (0:ℝ) 1
  norm_num

theorem legal_far (T : ℕ) :
    LegalFeedback seg guessSchedule (vectorSquare farTarget) 0 canonicalPolicy T :=
  vector_square_canonical _ _ _ valid_start _

theorem empty_feedback (z : ℕ → ℝ) :
    LegalFeedback seg guessSchedule (vectorSquare z) 0 canonicalPolicy 0 :=
  vector_square_canonical _ _ _ valid_start 0

theorem first_slope :
    selected seg guessSchedule (vectorSquare farTarget) 0 canonicalPolicy 0 = -4 := by
  rw [vector_square_slope seg farTarget _ _ 1 (legal_far 1) 0 (by norm_num), output_zero]
  norm_num [farTarget]

theorem full_projection : chosen farTarget 1 = 1 := by
  have h := vector_square_update seg farTarget _ _ 1 (legal_far 1) 0 (by norm_num)
  rw [output_zero, BanditRL.OnlineGradientDescent.project_unitInterval] at h
  simpa [farTarget] using h

theorem next_slope :
    selected seg guessSchedule (vectorSquare farTarget) 0 canonicalPolicy 1 = 8 := by
  rw [vector_square_slope seg farTarget _ _ 2 (legal_far 2) 1 (by norm_num)]
  change (2:ℝ) • (chosen farTarget 1 - farTarget 1) = 8
  norm_num [full_projection,farTarget]

theorem next_projection : chosen farTarget 2 = 0 := by
  have h := vector_square_update seg farTarget _ _ 2 (legal_far 2) 1 (by norm_num)
  rw [Nat.cast_one] at h
  change chosen farTarget 2 = project seg
    (chosen farTarget 1 + (1/((1:ℝ)+1)) • (farTarget 1 - chosen farTarget 1)) at h
  rw [full_projection, BanditRL.OnlineGradientDescent.project_unitInterval] at h
  norm_num [farTarget] at h
  exact h

end Tests.OnlineVectorDescentCanary
