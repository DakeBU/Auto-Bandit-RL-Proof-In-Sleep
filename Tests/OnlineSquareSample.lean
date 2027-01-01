import BanditRLProof.OnlineSquareSample
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace Tests.OnlineSquareSampleCanary

open BanditRL.OnlineRisk

theorem numeric_inner (x y : ℝ) : inner ℝ x y = y*x := rfl

theorem exact_fit : squareSample (2:ℝ) (3,6) = 0 := by
  rw [(square_fit _ _ _).2]
  norm_num [numeric_inner]

theorem residual_scale : squareSample (2:ℝ) (3,4) = 4 := by
  rw [(example_3_12 (2:ℝ)).2]
  norm_num [numeric_inner]

theorem noisy_floor (x : ℝ) :
    1 ≤ (squareSample x (1,1) + squareSample x (1,-1)) / 2 := by
  rw [opposite_targets]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem noisy_minimum (x : ℝ) :
    (squareSample x (1,1) + squareSample x (1,-1)) / 2 = 1 ↔ x = 0 := by
  rw [opposite_targets]
  simp [numeric_inner]

theorem regression_unbounded (M : ℝ) : ∃ y : ℝ, M < squareSample (0:ℝ) (0,y) := by
  refine ⟨M+1, ?_⟩
  simp only [squareSample, inner_zero_left, zero_sub, neg_sq]
  nlinarith [sq_nonneg (M+1/2)]

theorem zero_features (y : ℝ) :
    squareSample (0 : EuclideanSpace ℝ (Fin 0)) (0,y) = y^2 := by
  simp [squareSample]

end Tests.OnlineSquareSampleCanary
