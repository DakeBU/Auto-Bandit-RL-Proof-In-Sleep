import BanditRLProof.OnlineGuessingPath

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.11 and the strategy of Theorem 1.3, pp. 1, 3–4 and 37–38.
Example 4.11. Use the bound on selected gradients on the closed interval and the actual achieved optimum over fixed guesses. The initial half gives the same Chapter 1 path with the sharper bound.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

theorem guess_comparator (y : ℕ → ℝ) (x₁ : ℝ) (hx : x₁ ∈ Icc (0:ℝ) 1)
    (T : ℕ) (ht : 0 < T) (hy : ∀ t < T, y t ∈ Icc (0:ℝ) 1)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) :
    regret unitInterval guessSchedule (squareStream y) x₁ observedSlope u T ≤ 1 + Real.log T := by
  have hs : guessSchedule = curvedStep (fun _ => 2) := by
    funext t
    rw [constant_step,guessSchedule,one_div,mul_comm]
  have hb (t : ℕ) (h : t < T) :
      ‖selected unitInterval (curvedStep (fun _ => 2)) (squareStream y) x₁ observedSlope t‖ ≤ 2 := by
    rw [← hs]
    exact square_norm y x₁ hx t (hy t h)
  have h := bounded_regret unitInterval 2 (by norm_num) (squareStream y) x₁ observedSlope T hx
    (fun t _ => square_available y t) (fun t _ => square_modulus y t)
    (square_feedback _ y x₁ T) 2 hb u hu
  cases T with
  | zero => exact False.elim ((lt_irrefl 0) ht)
  | succ n =>
    rw [hs]
    simpa only [show (2:ℝ)^2 / (2*2) = 1 by norm_num,one_mul] using h

theorem example_4_11 (y : ℕ → ℝ) (x₁ : ℝ) (hx : x₁ ∈ Icc (0:ℝ) 1)
    (T : ℕ) (ht : 0 < T) (hy : ∀ t < T, y t ∈ Icc (0:ℝ) 1) :
    squaredBestRegret y (output unitInterval guessSchedule (squareStream y) x₁ observedSlope) T ≤ 1 + Real.log T := by
  rw [squaredBestRegret_eq_comparatorRegret y _ T hy]
  have h := guess_comparator y x₁ hx T ht hy (empiricalMean y T) (empiricalMean_mem y T ht hy)
  simpa only [regret,squareStream,EReal.toReal_coe,Finset.sum_sub_distrib,comparatorRegret] using h

theorem mean_regret_log (y : ℕ → ℝ) (T : ℕ) (ht : 0 < T) (hy : ∀ t < T, y t ∈ Icc (0:ℝ) 1) :
    squaredBestRegret y (meanPredict y) T ≤ 1 + Real.log T := by
  have h := example_4_11 y (1/2) (by norm_num) T ht hy
  have he : (∑ t ∈ range T,
      (output unitInterval guessSchedule (squareStream y) (1/2) observedSlope t - y t)^2) =
      ∑ t ∈ range T, (meanPredict y t - y t)^2 := by
    apply sum_congr rfl
    intro t h
    rw [mean_path y t (fun i hi => hy i (hi.trans (mem_range.mp h)))]
  unfold squaredBestRegret at h ⊢
  rw [he] at h
  exact h

end BanditRL.OnlineSubgradientPolicy
