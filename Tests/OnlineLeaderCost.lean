import BanditRLProof.OnlineLeaderCost
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineLeaderCostCanary

open BanditRL.OnlineSubgradientPolicy

theorem empty_loss (y : ℕ → ℝ) (u : ℝ) :
    (∑ i ∈ range 0, (u-y i)^2) =
      (∑ i ∈ range 0, (output unitInterval guessSchedule (squareStream y) (-4) observedSlope 0-y i)^2) +
        (0:ℝ) * (u-output unitInterval guessSchedule (squareStream y) (-4) observedSlope 0)^2 := by
  simpa only [Nat.cast_zero] using guess_leader_cost y (-4) 0 (by simp) u

theorem full_loss (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    (∑ i ∈ range t, ((3:ℝ)-y i)^2) =
      (∑ i ∈ range t, (output unitInterval guessSchedule (squareStream y) 0 observedSlope t-y i)^2) +
        t * (3-output unitInterval guessSchedule (squareStream y) 0 observedSlope t)^2 :=
  guess_leader_cost y 0 t hy 3

theorem empty_tie (y : ℕ → ℝ) (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    ∀ v ∈ Icc (0:ℝ) 1, (∑ i ∈ range 0, (u-y i)^2) ≤ ∑ i ∈ range 0, (v-y i)^2 :=
  ((guess_leader_characterization y 0 0 (by simp) u).2 ⟨hu, Or.inl rfl⟩).2

theorem excludes_outside (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    ¬ ((2:ℝ) ∈ Icc (0:ℝ) 1 ∧ ∀ v ∈ Icc (0:ℝ) 1,
      (∑ i ∈ range t, (2-y i)^2) ≤ ∑ i ∈ range t, (v-y i)^2) := by
  rw [guess_leader_characterization y 0 t hy 2]
  norm_num

theorem after_first (y : ℕ → ℝ) (h : y 0 ∈ Icc (0:ℝ) 1) :
    output unitInterval guessSchedule (squareStream y) (-2) observedSlope 1 = y 0 := by
  have e := guess_leader_state y (-2) 1 (by simpa using h)
  rw [ftlState_first] at e
  exact (congrArg Prod.snd e).symm

theorem alternate_pair :
    output unitInterval guessSchedule (squareStream (fun j => if j = 0 then 0 else 1)) 0 observedSlope 2 = 1/2 := by
  have h := guess_leader_state (fun j => if j = 0 then 0 else 1) 0 2
    (by intro i _; by_cases h : i = 0 <;> norm_num [h])
  have e := congrArg Prod.snd h
  norm_num [ftlState, ftlMeanStep] at e
  exact e.symm

theorem same_bounded_start (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    ftlState (1/3) y t = (t, output unitInterval guessSchedule (squareStream y) (1/3) observedSlope t) :=
  guess_leader_state _ _ _ hy

end Tests.OnlineLeaderCostCanary
