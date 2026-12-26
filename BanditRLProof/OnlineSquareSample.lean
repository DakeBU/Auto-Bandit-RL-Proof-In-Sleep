import BanditRLProof.OnlineHingeTraining
import BanditRLProof.OnlineLogisticSupport
import BanditRLProof.OnlineFairSign
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 3.12–3.14, printed pp. 29–30, PDF pp. 41–42.
Example 3.12. Measurable square loss for a linear predictor and a real response. Include the fit criterion and the loss of two opposite responses.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace BanditRL.OnlineRisk

def squareSample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (ξ : E × ℝ) : ℝ := (inner ℝ ξ.1 x - ξ.2)^2

theorem example_3_12 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) :
    Measurable (squareSample x) ∧
      ∀ z y, squareSample x (z,y) = (inner ℝ z x - y)^2 := by
  refine ⟨?_, fun _ _ => rfl⟩
  unfold squareSample
  fun_prop

theorem square_fit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) (z : E) (y : ℝ) :
    0 ≤ squareSample x (z,y) ∧ (squareSample x (z,y) = 0 ↔ inner ℝ z x = y) := by
  simp only [squareSample]
  exact ⟨sq_nonneg _, by rw [sq_eq_zero_iff, sub_eq_zero]⟩

theorem opposite_targets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x z : E) :
    (squareSample x (z,1) + squareSample x (z,-1)) / 2 = (inner ℝ z x)^2 + 1 := by
  simp only [squareSample]
  ring

end BanditRL.OnlineRisk
