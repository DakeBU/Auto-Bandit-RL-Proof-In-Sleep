import BanditRLProof.OnlineMeanLeader

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Example 7.26, using the game on pp. 1 and 3 and the bound on p. 119.
Derive a residual bound and logarithmic regret for the guessing game from exact leader stability.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineGradientDescent (unitInterval)

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem guess_charge (y : ℕ → ℝ) (i : ℕ) (p : ℝ) :
    1/2 * (‖guessDual y i p‖^2 / (∑ _j ∈ range (i+1), (2:ℝ))) =
      (p-y i)^2 / ((i:ℝ)+1) := by
  rw [guess_norm,mul_pow,sq_abs,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  have hn : 0 < (i:ℝ)+1 := by positivity
  field_simp

theorem guess_adaptive (y : ℕ → ℝ) (T : ℕ) {x : ℕ → ℝ}
    (hx : play (Icc (0:ℝ) 1) 0 (squareStream y) x T) {u : ℝ} (hu : u ∈ (Icc (0:ℝ) 1)) :
    comparatorRegret (fun i z => (z-y i)^2) x u T ≤
      ∑ i ∈ range T, (x i-y i)^2 / ((i:ℝ)+1) := by
  have h := exact_regret (convex_Icc _ _) (guess_losses y T) (by intro _; norm_num) hx hu
    (fun i => guessDual y i (x i)) (fun i _ => guess_support y i (x i))
  simp only [squareStream,EReal.toReal_coe] at h
  refine h.trans_eq ?_
  rw [mul_sum]
  exact sum_congr rfl fun i _ => guess_charge y i (x i)

theorem guess_log (y : ℕ → ℝ) (T : ℕ) (hy : ∀ i < T, y i ∈ (Icc (0:ℝ) 1))
    {x : ℕ → ℝ} (hx : play (Icc (0:ℝ) 1) 0 (squareStream y) x T) {u : ℝ} (hu : u ∈ (Icc (0:ℝ) 1)) :
    comparatorRegret (fun i z => (z-y i)^2) x u T ≤ 1 + Real.log T := by
  have h := exact_logarithm (convex_Icc _ _) (guess_losses y T) (m := 2) (by norm_num)
    (fun _ _ => le_rfl) hx hu (fun i => guessDual y i (x i)) (fun i _ => guess_support y i (x i))
    2 (fun i hi => guess_dual_bound y i (hx i hi).1 (hy i hi))
  norm_num [squareStream] at h
  exact h

theorem example_7_26 (y : ℕ → ℝ) (T : ℕ) (hT : 0 < T)
    (hy : ∀ i < T, y i ∈ (Icc (0:ℝ) 1)) {p : ℝ} (hp : p ∈ (Icc (0:ℝ) 1)) :
    play (Icc (0:ℝ) 1) 0 (squareStream y) (ftlPredict p y) T ∧
    squaredBestRegret y (ftlPredict p y) T ≤ 1 + Real.log T ∧
    ∀ x, play (Icc (0:ℝ) 1) 0 (squareStream y) x T → squaredBestRegret y x T ≤ 1 + Real.log T := by
  have h (x : ℕ → ℝ) (hx : play (Icc (0:ℝ) 1) 0 (squareStream y) x T) :
      squaredBestRegret y x T ≤ 1 + Real.log T := by
    rw [squaredBestRegret_eq_comparatorRegret y x T hy]
    exact guess_log y T hy hx (empiricalMean_mem y T hT hy)
  have hx : play (Icc (0:ℝ) 1) 0 (squareStream y) (ftlPredict p y) T :=
    fun i hi => guess_trace y T hy hp i (Nat.lt_succ_of_lt hi)
  exact ⟨hx,h _ hx,h⟩

end BanditRL.OnlineLearning.Leader
