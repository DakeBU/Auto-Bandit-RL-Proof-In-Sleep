import BanditRLProof.OnlineLeaderPath
import Tests.OnlineLeaderCost
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace Tests.OnlineLeaderPathCanary

open BanditRL.OnlineSubgradientPolicy Tests.OnlineLeaderCostCanary

theorem empty_disagreement (y : ℕ → ℝ) :
    output unitInterval guessSchedule (squareStream y) 0 observedSlope 0 ≠ ftlPredict (1/2) y 0 := by
  intro h
  have e := (guess_matches_leader_iff y 0 (1/2) 0 (by simp)).1 h rfl
  norm_num at e

theorem positive_agreement (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) (ht : 0 < t) :
    output unitInterval guessSchedule (squareStream y) 0 observedSlope t = ftlPredict (1/2) y t :=
  (guess_matches_leader_iff y 0 (1/2) t hy).2 (fun h => (ht.ne' h).elim)

theorem empty_horizon (y : ℕ → ℝ) :
    output unitInterval guessSchedule (squareStream y) 0 observedSlope 0 = ftlPredict 0 y 0 :=
  (problem_4_1 y 0 (by simp) 0 le_rfl).1

theorem after_horizon (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    output unitInterval guessSchedule (squareStream y) 0 observedSlope t ∈ Icc (0:ℝ) 1 :=
  (problem_4_1 y t hy t le_rfl).2.1

theorem against_endpoint (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    (∑ i ∈ range t, (output unitInterval guessSchedule (squareStream y) 0 observedSlope t-y i)^2) ≤ ∑ i ∈ range t, (1-y i)^2 :=
  (problem_4_1 y t hy t le_rfl).2.2 1 (by norm_num)

theorem unrestricted_future :
    output unitInterval guessSchedule (squareStream (fun i => if i = 0 then 1 else 93)) 0 observedSlope 1 = 1 := by
  have q := problem_4_1 (fun i => if i = 0 then 1 else 93) 1 (by simp) 1 le_rfl
  simpa [ftlPredict, empiricalMean] using q.1

theorem path_equality (y : ℕ → ℝ) (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    ftlPredict 0 y t = output unitInterval guessSchedule (squareStream y) 0 observedSlope t := by
  apply guess_leader_forced y t hy (ftlPredict 0 y) (by simp [ftlPredict]) _ t le_rfl
  intro j hj
  obtain ⟨he,hm⟩ := problem_4_1 y t hy j hj
  rw [← he]
  exact hm

theorem vacuous_selection (y : ℕ → ℝ) (p : ℕ → ℝ) (h : p 0 = 0) :
    p 0 = output unitInterval guessSchedule (squareStream y) 0 observedSlope 0 := by
  apply guess_leader_forced y 0 (by simp) p h _ 0 le_rfl
  intro j hj
  have hj' := Nat.eq_zero_of_le_zero hj
  simp [hj', h]

end Tests.OnlineLeaderPathCanary
