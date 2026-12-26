import BanditRLProof.OnlineLogisticSample
import Tests.OnlineSquareSample
import Tests.OnlineHingeSample
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace Tests.OnlineLogisticSampleCanary

open BanditRL.OnlineRisk Tests.OnlineSquareSampleCanary Tests.OnlineHingeSampleCanary

def constantScore (w : ℝ) (_ : Unit) : ℝ := w

theorem at_log_two (b : Bool) :
    logisticSample constantScore 0 ((), b) = Real.log 2 := by
  norm_num [logisticSample, constantScore]

theorem positive_margin : logisticSample constantScore 2 ((),true) < Real.log 2 := by
  rw [← not_le, (logistic_threshold constantScore (2:ℝ) () true).2]
  norm_num [signedOutcome, constantScore]

theorem logistic_unbounded (M : ℝ) :
    M < logisticSample constantScore M ((),false) := by
  simp only [logisticSample, constantScore, signedOutcome, Bool.false_eq_true,
    if_false, neg_one_mul, neg_neg]
  rw [Real.lt_log_iff_exp_lt (by positivity)]
  linarith

theorem indexed_logistic (x : ℝ) :
    logisticLoss (fun _ : Fin 1 => (1:ℝ)) (signedOutcome ∘ fun _ => false) x 0 =
      logisticSample constantScore x ((),false) := by
  rw [← logistic_training_sample]
  simp [logisticSample, constantScore, numeric_inner]

theorem discrete_feature {D : Type*} [MeasurableSpace D] [MeasurableSingletonClass D]
    [Countable D] (f : D → ℝ) :
    Measurable (logisticSample (fun _ : Unit => f) ()) :=
  (example_3_14 (fun _ : Unit => f) () (measurable_of_countable _)).1

end Tests.OnlineLogisticSampleCanary
