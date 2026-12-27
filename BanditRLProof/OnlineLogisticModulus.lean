import BanditRLProof.OnlineLogMarginAxis

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.22 and Problem 4.4, pp. 42, 49.
Specialize to the two possible labels. Solve Problem 4.4 on the unit ball of features and connect the result to the existing indexed training loss.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineTraining

theorem logistic_signed_modulus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (z : E) (y : ℝ) (hy : y = -1 ∨ y = 1) (s : ℝ) :
    smoothRelative (fun w : E => ‖w‖)
      (fun w : E => Real.log (1 + Real.exp (-(y * inner ℝ z w)))) univ s ↔
      ‖z‖^2 / 4 ≤ s := by
  rcases hy with rfl | rfl
  · simpa using log_margin_modulus z s
  · simpa using log_margin_modulus (-z) s

theorem problem_4_4 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (z : E) (hz : ‖z‖ ≤ 1) (y : ℝ) (hy : y = -1 ∨ y = 1) :
    smoothRelative (fun w : E => ‖w‖)
      (fun w : E => Real.log (1 + Real.exp (-(y * inner ℝ z w)))) univ (1/4) := by
  apply (logistic_signed_modulus z y hy _).mpr
  nlinarith [norm_nonneg z]

theorem logistic_sample_smooth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : ℕ} (z : Fin N → E) (y : Fin N → ℝ) (i : Fin N)
    (hz : ‖z i‖ ≤ 1) (hy : y i = -1 ∨ y i = 1) :
    smoothRelative (fun w : E => ‖w‖) (fun x => logisticLoss z y x i) univ (1/4) := by
  exact problem_4_4 (z i) hz (y i) hy

end BanditRL.OnlineTraining
