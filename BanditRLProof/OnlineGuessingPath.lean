import BanditRLProof.OnlineSquareFeedback

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.11 and the strategy of Theorem 1.3, pp. 1, 3–4 and 37–38.
The 1/(2t) update is a running mean. At positive prefix lengths the initial input disappears. The initial half matches Chapter 1 at the empty prefix as well.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineLearning
open BanditRL.OnlineGradientDescent (unitInterval)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def guessSchedule (t : ℕ) : ℝ :=
  1/(2*((t:ℝ)+1))

theorem square_clamp (η : ℕ → ℝ) (y : ℕ → ℝ) (x₁ : ℝ) (t : ℕ) :
    let x := output unitInterval η (squareStream y) x₁ observedSlope t
    output unitInterval η (squareStream y) x₁ observedSlope (t+1) =
      min (max (x - 2 * η t * (x-y t)) 0) 1 := by
  intro x
  rw [output_succ,observed_square,BanditRL.OnlineGradientDescent.project_unitInterval]
  dsimp only [x]
  rw [smul_eq_mul]
  congr 2
  ring

theorem square_norm (y : ℕ → ℝ) (x₁ : ℝ) (hx : x₁ ∈ Icc (0:ℝ) 1)
    (t : ℕ) (hy : y t ∈ Icc (0:ℝ) 1) :
    ‖selected unitInterval guessSchedule (squareStream y) x₁ observedSlope t‖ ≤ 2 := by
  rw [observed_square,← BanditRL.OnlineGradientDescent.gradient_square]
  exact BanditRL.OnlineGradientDescent.gradient_square_bound (y t) _ hy
    (output_mem unitInterval guessSchedule (squareStream y) x₁ observedSlope hx t)

theorem guess_is_mean (y : ℕ → ℝ) (x₁ : ℝ) (T : ℕ) (ht : 0 < T) (hy : ∀ t < T, y t ∈ Icc (0:ℝ) 1) :
    output unitInterval guessSchedule (squareStream y) x₁ observedSlope T = empiricalMean y T := by
  induction T with
  | zero => exact False.elim ((lt_irrefl 0) ht)
  | succ t ih =>
    have hm := empiricalMean_mem y (t+1) ht hy
    rw [square_clamp]
    have h (z : ℝ) (hz : 0 < t → z = empiricalMean y t) :
        z - 2 * guessSchedule t * (z-y t) = empiricalMean y (t+1) := by
      by_cases h0 : t = 0
      · simp [h0,guessSchedule,empiricalMean]
      · have hp := Nat.pos_of_ne_zero h0
        rw [hz hp,empiricalMean_update y t hp]
        unfold guessSchedule
        have hp' : 0 < (t:ℝ)+1 := by positivity
        field_simp
        ring
    rw [h _ (fun hn => ih hn (fun i hi => hy i (Nat.lt_succ_of_lt hi))),
      max_eq_left hm.1,min_eq_left hm.2]

theorem mean_path (y : ℕ → ℝ) (T : ℕ) (hy : ∀ t < T, y t ∈ Icc (0:ℝ) 1) :
    output unitInterval guessSchedule (squareStream y) (1/2) observedSlope T = meanPredict y T := by
  by_cases h : T = 0
  · simp [h,output_zero,meanPredict]
  rw [guess_is_mean y _ T (Nat.pos_of_ne_zero h) hy,meanPredict,if_neg h]

end BanditRL.OnlineSubgradientPolicy
