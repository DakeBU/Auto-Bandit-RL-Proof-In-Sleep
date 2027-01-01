import BanditRLProof.OnlineLogisticSample

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 3.12–3.14, printed pp. 29–30, PDF pp. 41–42.
A derived witness for Example 3.14. The finite network uses a hidden ReLU layer and two kinds of biases. Two opposite units recover any linear score.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace BanditRL.OnlineRisk

def hiddenScore {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] (w : (I → E) × (I → ℝ) × (I → ℝ) × ℝ) (z : E) : ℝ :=
  w.2.2.2 + ∑ i, w.2.2.1 i * max (inner ℝ z (w.1 i) + w.2.1 i) 0

theorem hidden_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {I : Type*} [Fintype I] (u : I → E) (b c : I → ℝ) (b₀ : ℝ) :
    Continuous (hiddenScore (u,b,c,b₀)) := by
  unfold hiddenScore
  fun_prop

theorem hidden_logistic {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {I : Type*} [Fintype I] (u : I → E) (b c : I → ℝ) (b₀ : ℝ) :
    Measurable (logisticSample hiddenScore (u,b,c,b₀)) ∧
      ∀ z y, logisticSample hiddenScore (u,b,c,b₀) (z,y) =
        Real.log (1 + Real.exp (-(signedOutcome y * (b₀ + ∑ i, c i * max (inner ℝ z (u i) + b i) 0)))) := by
  exact example_3_14 hiddenScore (u,b,c,b₀) (hidden_continuous u b c b₀).measurable

theorem hidden_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x z : E) :
    hiddenScore ((fun i : Bool => signedOutcome i • x), (fun _ => 0), signedOutcome, 0) z =
      inner ℝ z x := by
  simp [hiddenScore, signedOutcome]
  rcases le_total (inner ℝ z x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]
    ring

end BanditRL.OnlineRisk
