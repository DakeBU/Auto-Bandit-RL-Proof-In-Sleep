import BanditRLProof.OnlineGuessingDual

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Example 7.26, using the game on pp. 1 and 3 and the bound on p. 119.
Identify the full minimizing set at each positive prefix and the path from any feasible start.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineGradientDescent (unitInterval)

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem guess_objective (y : ℕ → ℝ) (i : ℕ) (z : ℝ) :
    obj 0 (squareStream y) i z = ((∑ j ∈ range i, (z-y j)^2 : ℝ) : EReal) := by
  unfold obj squareStream
  rw [sum_cast]
  simp only [Pi.zero_apply,EReal.coe_zero,zero_add]

theorem guess_choices (y : ℕ → ℝ) (i : ℕ) (hi : 0 < i)
    (hy : ∀ j < i, y j ∈ (Icc (0:ℝ) 1)) :
    choices (Icc (0:ℝ) 1) 0 (squareStream y) i = {empiricalMean y i} := by
  ext z
  rw [mem_singleton_iff]
  constructor
  · intro hz
    have h := hz.2 _ (empiricalMean_mem y i hi hy)
    rw [guess_objective,guess_objective,EReal.coe_le_coe_iff] at h
    exact empiricalMean_unique y i hi z h
  · rintro rfl
    refine ⟨empiricalMean_mem y i hi hy,fun u _ => ?_⟩
    rw [guess_objective,guess_objective,EReal.coe_le_coe_iff]
    exact empiricalMean_minimizes y i hi u

theorem guess_trace (y : ℕ → ℝ) (T : ℕ) (hy : ∀ i < T, y i ∈ (Icc (0:ℝ) 1))
    {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (squareStream y) (ftlPredict p y) (T+1) := by
  intro i hi
  by_cases h : i=0
  · rw [h,empty_choices,ftlPredict,if_pos rfl]
    exact hp
  · rw [guess_choices y i (Nat.pos_of_ne_zero h) (fun j hj => hy j (by omega)),
      ftlPredict,if_neg h]
    exact mem_singleton _

theorem guess_descent (y : ℕ → ℝ) (T : ℕ) (hy : ∀ i < T, y i ∈ (Icc (0:ℝ) 1))
    {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (squareStream y)
      (output unitInterval guessSchedule (squareStream y) p observedSlope) (T+1) := by
  intro i hi
  have h := guess_trace y T hy hp i hi
  by_cases he : i=0
  · simpa only [he,output_zero,ftlPredict,if_true] using h
  · rw [guess_is_mean y p i (Nat.pos_of_ne_zero he) (fun j hj => hy j (by omega))]
    simpa only [ftlPredict,if_neg he] using h

end BanditRL.OnlineLearning.Leader
