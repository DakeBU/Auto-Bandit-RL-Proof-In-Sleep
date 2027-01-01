import BanditRLProof.OnlineGuessingLogarithm
import BanditRLProof.OnlineLearningFTLState

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.11 and Problem 4.1, pp. 1, 3, 11, 38, 49.
Expand prefix loss at the actual projected iterate. Characterize all interval minimizers including the first tie and recover the count-and-mean state.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem guess_leader_cost (y : ℕ → ℝ) (x₁ : ℝ)
    (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) (u : ℝ) :
    (∑ i ∈ range t, (u - y i)^2) =
      (∑ i ∈ range t, (output unitInterval guessSchedule (squareStream y) x₁ observedSlope t - y i)^2) +
        t * (u - output unitInterval guessSchedule (squareStream y) x₁ observedSlope t)^2 := by
  by_cases ht : t = 0
  · simp [ht]
  have hp := Nat.pos_of_ne_zero ht
  rw [guess_is_mean y x₁ t hp hy]
  exact empiricalMean_decomposition y t hp u

theorem guess_leader_characterization (y : ℕ → ℝ) (x₁ : ℝ)
    (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) (u : ℝ) :
    (u ∈ Icc (0:ℝ) 1 ∧ ∀ v ∈ Icc (0:ℝ) 1,
      (∑ i ∈ range t, (u - y i)^2) ≤ (∑ i ∈ range t, (v - y i)^2)) ↔
    u ∈ Icc (0:ℝ) 1 ∧ (t = 0 ∨ u = output unitInterval guessSchedule (squareStream y) x₁ observedSlope t) := by
  by_cases ht : t = 0
  · simp [ht]
  have hp := Nat.pos_of_ne_zero ht
  rw [guess_is_mean y x₁ t hp hy]
  constructor
  · rintro ⟨hu,hm⟩
    exact ⟨hu, Or.inr (empiricalMean_unique y t hp u
      (hm _ (empiricalMean_mem y t hp hy)))⟩
  · rintro ⟨hu,h | h⟩
    · exact (ht h).elim
    · subst u
      exact ⟨hu, fun v _ => empiricalMean_minimizes y t hp v⟩

theorem guess_leader_state (y : ℕ → ℝ) (x₁ : ℝ)
    (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    ftlState x₁ y t = (t, output unitInterval guessSchedule (squareStream y) x₁ observedSlope t) := by
  rw [ftlState_eq_predict]
  by_cases ht : t = 0
  · simp [ht, ftlPredict, output_zero]
  rw [guess_is_mean y x₁ t (Nat.pos_of_ne_zero ht) hy, ftlPredict, if_neg ht]

end BanditRL.OnlineSubgradientPolicy
