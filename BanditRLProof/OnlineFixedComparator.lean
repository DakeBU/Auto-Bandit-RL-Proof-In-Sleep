import BanditRLProof.OnlineAntipodes

/-!
Francesco Orabona, arXiv 1912.13213v10, Exercise 5.1, p. 59. See Theorem 5.1, pp. 50–51.
Construct global convex Lipschitz losses while leaving the comparator direction free.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem problem_5_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (B : (t : ℕ) → (Fin t → (E → ℝ)) → E) (U : ℝ) (hU : 0 < U) (L : ℝ≥0)
    (n : ℕ) (_hn : 0 < n) :
    ∃ y : E, ‖y‖ = U ∧ ∃ loss : ℕ → E → ℝ,
      (∀ t < n, ConvexOn ℝ Set.univ (loss t) ∧ LipschitzWith L (loss t)) ∧
      (1/2 : ℝ) * ‖y‖ * (L:ℝ) * Real.sqrt (n:ℝ) ≤
        comparatorRegret loss (fun t => B t (fun i => loss i.val)) y n := by
  obtain ⟨g,hg,y,hy,hw⟩ := fixed_size_dual (lossToDual B) U L hU L.coe_nonneg n
  refine ⟨y,hy,fun t x => g t x,fun t ht =>
    ⟨dual_convex_loss (g t),dual_lipschitz_loss (g t) L (hg t ht).le⟩,?_⟩
  have hp : dualPlay (lossToDual B) g = (fun t => B t (fun i x => g i.val x)) :=
    funext (loss_to_dual_play B g)
  rw [hp] at hw
  rw [hy]
  have hr : (1:ℝ) ≤ Real.sqrt 2 := by
    exact (by norm_num : (1:ℝ) ≤ Real.sqrt 1).trans (Real.sqrt_le_sqrt (by norm_num))
  refine le_trans ?_ hw
  have h := mul_le_mul_of_nonneg_right hr
    (show 0 ≤ U * (L:ℝ) * Real.sqrt (n:ℝ) by positivity)
  linarith only [h]

end BanditRL.OnlineLower
