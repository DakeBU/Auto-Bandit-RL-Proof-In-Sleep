import BanditRLProof.OnlineHingeSample
import Tests.OnlineSquareSample
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace Tests.OnlineHingeSampleCanary

open BanditRL.OnlineRisk Tests.OnlineSquareSampleCanary

theorem sign_encoding (b : Bool) : signedOutcome b = -1 ∨ signedOutcome b = 1 := by
  cases b <;> simp [signedOutcome]

theorem zero_margin (b : Bool) (x : ℝ) : hingeSample x (0,b) = 1 := by
  rw [(example_3_13 x).2]
  simp

theorem margin_one : hingeSample (1:ℝ) (1,true) = 0 := by
  rw [(hinge_thresholds _ _ _).1]
  norm_num [signedOutcome, numeric_inner]

theorem wrong_sign : hingeSample (2:ℝ) (1,false) = 3 := by
  rw [(example_3_13 (2:ℝ)).2]
  norm_num [signedOutcome, numeric_inner]

theorem reversed_label (x z : ℝ) :
    hingeSample x (-z,false) = hingeSample x (z,true) := by
  rw [(example_3_13 x).2, (example_3_13 x).2]
  simp [signedOutcome]

theorem indexed_wrong_sign :
    labeledHinge (fun _ : Fin 1 => (1:ℝ)) (signedOutcome ∘ fun _ => false) 2 0 = 3 := by
  rw [← hinge_training_sample]
  exact wrong_sign

end Tests.OnlineHingeSampleCanary
