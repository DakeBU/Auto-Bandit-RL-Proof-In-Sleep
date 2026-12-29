import BanditRLProof.OnlineMartingaleTails
import Tests.OnlineMartingaleMoments
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace Tests.OnlineMartingaleTailsCanary

open BanditRL.OnlineDeviation Tests.OnlineMartingaleMomentsCanary

theorem upper_exact :
    flip.real {b | (1 : ℝ) ≤ value 1 b - value 0 b} = 1/2 := by
  have h : {b | (1 : ℝ) ≤ value 1 b - value 0 b} = {true} := by
    ext b
    cases b <;> norm_num [value]
  rw [h, singleton]

theorem lower_exact :
    flip.real {b | (1 : ℝ) ≤ value 0 b - value 1 b} = 1/2 := by
  have h : {b | (1 : ℝ) ≤ value 0 b - value 1 b} = {false} := by
    ext b
    cases b <;> norm_num [value]
  rw [h, singleton]

theorem closed_tails :
    flip.real {b | (1 : ℝ) ≤ value 1 b - value 0 b} ≤ Real.exp (-1/2) ∧
    flip.real {b | (1 : ℝ) ≤ value 0 b - value 1 b} ≤ Real.exp (-1/2) := by
  have h := theorem_3_9 flip visible value one_toss 1 zero_lt_one unit_differences
    (by decide) 1 zero_le_one
  norm_num [show Fin.last 1 = 1 from rfl] at h ⊢
  exact h

theorem absolute_requires_more :
    Real.exp (-1/2) < flip.real {b | (1 : ℝ) ≤ |value 1 b - value 0 b|} := by
  have h : {b | (1 : ℝ) ≤ |value 1 b - value 0 b|} = Set.univ := by
    ext b
    cases b <;> norm_num [value]
  rw [h, probReal_univ, Real.exp_lt_one_iff]
  norm_num

theorem degenerate (T : ℕ) :
    (fun b => value 1 b) =ᵐ[flip] (fun b => value 1 b) :=
  zero_differences flip (T := T) (fun _ => value 1)
    (fun _ => Filter.Eventually.of_forall fun b => by simp)

theorem zero_horizon (Z : Fin 1 → Bool → ℝ) : Z (Fin.last 0) =ᵐ[flip] Z 0 :=
  zero_differences flip (T := 0) Z (fun i => Fin.elim0 i)

theorem negative_exact :
    Real.exp (-1/2) < flip.real {_b | (-1 : ℝ) ≤ (0 : ℝ) - 0} := by
  have h := (negative_threshold flip visible).2.2
  norm_num at h ⊢
  exact h

end Tests.OnlineMartingaleTailsCanary
