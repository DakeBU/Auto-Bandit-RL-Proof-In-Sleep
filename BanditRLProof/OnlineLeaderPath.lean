import BanditRLProof.OnlineLeaderCost

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.11 and Problem 4.1, pp. 1, 3, 11, 38, 49.
Solve Problem 4.1 for the zero tie and characterize the path of every leader with that tie.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem guess_matches_leader_iff (y : ℕ → ℝ) (x₁ u : ℝ)
    (t : ℕ) (hy : ∀ i < t, y i ∈ Icc (0:ℝ) 1) :
    output unitInterval guessSchedule (squareStream y) x₁ observedSlope t = ftlPredict u y t ↔
      (t = 0 → x₁ = u) := by
  by_cases ht : t = 0
  · simp [ht, ftlPredict, output_zero]
  rw [guess_is_mean y x₁ t (Nat.pos_of_ne_zero ht) hy, ftlPredict, if_neg ht]
  simp [ht]

theorem problem_4_1 (y : ℕ → ℝ) (T : ℕ) (hy : ∀ i < T, y i ∈ Icc (0:ℝ) 1) :
    ∀ t ≤ T, output unitInterval guessSchedule (squareStream y) 0 observedSlope t = ftlPredict 0 y t ∧
      output unitInterval guessSchedule (squareStream y) 0 observedSlope t ∈ Icc (0:ℝ) 1 ∧
      ∀ v ∈ Icc (0:ℝ) 1,
        (∑ i ∈ range t, (output unitInterval guessSchedule (squareStream y) 0 observedSlope t - y i)^2) ≤ (∑ i ∈ range t, (v - y i)^2) := by
  intro t ht
  have hy' : ∀ i < t, y i ∈ Icc (0:ℝ) 1 := fun i hi => hy i (hi.trans_le ht)
  have he := (guess_matches_leader_iff y 0 0 t hy').2 (fun _ => rfl)
  refine ⟨he, (guess_leader_characterization y 0 t hy' _).2 ⟨?_, Or.inr rfl⟩⟩
  rw [he]
  exact ftlPredict_mem _ _ _ (by norm_num) hy'

theorem guess_leader_forced (y : ℕ → ℝ) (T : ℕ) (hy : ∀ i < T, y i ∈ Icc (0:ℝ) 1)
    (p : ℕ → ℝ) (hzero : p 0 = 0)
    (hmin : ∀ t ≤ T, p t ∈ Icc (0:ℝ) 1 ∧ ∀ v ∈ Icc (0:ℝ) 1,
      (∑ i ∈ range t, (p t - y i)^2) ≤ (∑ i ∈ range t, (v - y i)^2)) :
    ∀ t ≤ T, p t = output unitInterval guessSchedule (squareStream y) 0 observedSlope t := by
  intro t ht
  have hy' : ∀ i < t, y i ∈ Icc (0:ℝ) 1 := fun i hi => hy i (hi.trans_le ht)
  rcases ((guess_leader_characterization y 0 t hy' (p t)).1 (hmin t ht)).2 with h | h
  · subst t
    rw [hzero, output_zero]
  · exact h

end BanditRL.OnlineSubgradientPolicy
