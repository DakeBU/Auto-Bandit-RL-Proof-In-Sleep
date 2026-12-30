import BanditRLProof.OnlineGuessingLeader

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 120, Example 7.26, using the game on pp. 1 and 3 and the bound on p. 119.
Recover an exact residual identity, including the improvement for each fixed comparator.
-/

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineGradientDescent (unitInterval)

noncomputable section

namespace BanditRL.OnlineLearning.Leader

theorem residual_step (y : ℕ → ℝ) (i : ℕ) (p : ℝ) :
    (∑ j ∈ range (i+1), (empiricalMean y (i+1)-y j)^2) =
      (∑ j ∈ range i, (empiricalMean y i-y j)^2) +
        (i:ℝ) / ((i:ℝ)+1) * (ftlPredict p y i-y i)^2 := by
  by_cases h : i=0
  · subst i
    simp [empiricalMean]
  rw [sum_range_succ,empiricalMean_decomposition y i (Nat.pos_of_ne_zero h),
    empiricalMean_succ,ftlPredict,if_neg h]
  have hn : 0 < (i:ℝ)+1 := by positivity
  field_simp
  ring

theorem residual_sum (y : ℕ → ℝ) (T : ℕ) (p : ℝ) :
    (∑ i ∈ range T, (ftlPredict p y i-y i)^2) -
      (∑ i ∈ range T, (empiricalMean y T-y i)^2) =
        ∑ i ∈ range T, (ftlPredict p y i-y i)^2 / ((i:ℝ)+1) := by
  induction T with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,residual_step y i p,sum_range_succ,← ih]
    have hn : 0 < (i:ℝ)+1 := by positivity
    field_simp
    ring

theorem residual_best (y : ℕ → ℝ) (T : ℕ) (hy : ∀ i < T, y i ∈ (Icc (0:ℝ) 1)) (p : ℝ) :
    squaredBestRegret y (ftlPredict p y) T =
      ∑ i ∈ range T, (ftlPredict p y i-y i)^2 / ((i:ℝ)+1) := by
  rw [squaredBestRegret_eq_comparatorRegret y _ T hy]
  exact residual_sum y T p

theorem residual_comparator (y : ℕ → ℝ) (T : ℕ) (p u : ℝ) :
    comparatorRegret (fun i z => (z-y i)^2) (ftlPredict p y) u T =
      (∑ i ∈ range T, (ftlPredict p y i-y i)^2 / ((i:ℝ)+1)) -
        (T:ℝ) * (u-empiricalMean y T)^2 := by
  by_cases hT : T=0
  · simp [hT,comparatorRegret]
  rw [comparatorRegret,empiricalMean_decomposition y T (Nat.pos_of_ne_zero hT),
    ← residual_sum y T p]
  ring

end BanditRL.OnlineLearning.Leader
