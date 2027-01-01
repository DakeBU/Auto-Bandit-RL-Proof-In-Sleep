import BanditRLProof.OnlineSquareSample

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 3.12–3.14, printed pp. 29–30, PDF pp. 41–42.
Example 3.13. Boolean labels encode the two signs. Recover the indexed training hinge and identify the two margin thresholds.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace BanditRL.OnlineRisk

def hingeSample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : E) (ξ : E × Bool) : ℝ :=
  (sourceHinge (signedOutcome ξ.2 • ξ.1) x).toReal

theorem example_3_13 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) :
    Measurable (hingeSample x) ∧
      ∀ z y, hingeSample x (z,y) = max (1 - signedOutcome y * inner ℝ z x) 0 := by
  have hs : Measurable signedOutcome := Measurable.of_discrete
  have eq (ξ : E × Bool) : hingeSample x ξ =
      max (1 - signedOutcome ξ.2 * inner ℝ ξ.1 x) 0 := by
    simp only [hingeSample, sourceHinge, EReal.toReal_coe, real_inner_smul_left]
  refine ⟨?_, fun z y => eq (z,y)⟩
  rw [funext eq]
  fun_prop

theorem hinge_training_sample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (z : Fin N → E) (y : Fin N → Bool) (x : E) (i : Fin N) :
    hingeSample x (z i,y i) = labeledHinge z (signedOutcome ∘ y) x i := by
  rfl

theorem hinge_thresholds {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) (z : E) (y : Bool) :
    (hingeSample x (z,y) = 0 ↔ 1 ≤ signedOutcome y * inner ℝ z x) ∧
      (1 ≤ hingeSample x (z,y) ↔ signedOutcome y * inner ℝ z x ≤ 0) := by
  simp only [hingeSample, sourceHinge, EReal.toReal_coe, real_inner_smul_left]
  constructor
  · rw [max_eq_right_iff, sub_nonpos]
  · rw [le_max_iff]
    constructor
    · rintro (h|h) <;> linarith
    · exact fun h => Or.inl (by linarith)

end BanditRL.OnlineRisk
