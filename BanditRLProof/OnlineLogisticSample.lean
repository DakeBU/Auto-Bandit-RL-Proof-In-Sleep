import BanditRLProof.OnlineHingeSample

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 3.12–3.14, printed pp. 29–30, PDF pp. 41–42.
Example 3.14. A score measurable in its feature at the fixed weight gives a measurable logistic loss. The linear case uses the shared indexed logistic training loss.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace BanditRL.OnlineRisk

def logisticSample {E W : Type*} (φ : W → E → ℝ) (w : W) (ξ : E × Bool) : ℝ :=
  Real.log (1 + Real.exp (-(signedOutcome ξ.2 * φ w ξ.1)))

theorem example_3_14 {E W : Type*} [MeasurableSpace E]
    (φ : W → E → ℝ) (w : W) (hm : Measurable (φ w)) :
    Measurable (logisticSample φ w) ∧
      ∀ z y, logisticSample φ w (z,y) = Real.log (1 + Real.exp (-(signedOutcome y * φ w z))) := by
  refine ⟨?_, fun _ _ => rfl⟩
  have hs : Measurable signedOutcome := Measurable.of_discrete
  unfold logisticSample
  fun_prop

theorem logistic_training_sample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (z : Fin N → E) (y : Fin N → Bool) (x : E) (i : Fin N) :
    logisticSample (fun v z => inner ℝ z v) x (z i,y i) =
      logisticLoss z (signedOutcome ∘ y) x i := by
  rfl

theorem logistic_threshold {E W : Type*} (φ : W → E → ℝ) (w : W) (z : E) (y : Bool) :
    0 < logisticSample φ w (z,y) ∧
      (Real.log 2 ≤ logisticSample φ w (z,y) ↔ signedOutcome y * φ w z ≤ 0) := by
  unfold logisticSample
  dsimp only
  have hp := Real.exp_pos (-(signedOutcome y * φ w z))
  refine ⟨Real.log_pos (by linarith), ?_⟩
  rw [Real.log_le_log_iff (by norm_num) (by linarith)]
  rw [show (2:ℝ) = 1 + 1 by norm_num, add_le_add_iff_left, Real.one_le_exp_iff, neg_nonneg]

end BanditRL.OnlineRisk
