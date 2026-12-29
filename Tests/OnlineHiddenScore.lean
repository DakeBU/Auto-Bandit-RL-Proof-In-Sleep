import BanditRLProof.OnlineHiddenScore
import Tests.OnlineSquareSample
import Tests.OnlineHingeSample
import Tests.OnlineLogisticSample
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineConvex BanditRL.OnlineBetting

noncomputable section
namespace Tests.OnlineHiddenScoreCanary

open BanditRL.OnlineRisk Tests.OnlineSquareSampleCanary Tests.OnlineHingeSampleCanary Tests.OnlineLogisticSampleCanary

def bend : (Unit → ℝ) × (Unit → ℝ) × (Unit → ℝ) × ℝ :=
  (fun _ => 2, fun _ => -1, fun _ => 3, -2)

theorem below_bend : hiddenScore bend 0 = -2 := by
  norm_num [bend, hiddenScore]

theorem at_bend : hiddenScore bend (1/2) = -2 := by
  norm_num [bend, hiddenScore, numeric_inner]

theorem above_bend : hiddenScore bend 1 = 1 := by
  norm_num [bend, hiddenScore, numeric_inner]

theorem nonlinear_score :
    hiddenScore bend (1/2) ≠ (hiddenScore bend 0 + hiddenScore bend 1) / 2 := by
  rw [at_bend, below_bend, above_bend]
  norm_num

theorem no_units (z : ℝ) :
    hiddenScore ((fun _ : Fin 0 => (3:ℝ)),fun _ => 1,fun _ => -2,5) z = 5 := by
  simp [hiddenScore]

theorem network_loss : Measurable (logisticSample hiddenScore bend) :=
  (hidden_logistic bend.1 bend.2.1 bend.2.2.1 bend.2.2.2).1

theorem signed_recovery (x z : ℝ) (b : Bool) :
    logisticSample hiddenScore
      ((fun i : Bool => signedOutcome i • x), (fun _ => 0), signedOutcome, 0) (z,b) =
      logisticSample (fun v u => inner ℝ u v) x (z,b) := by
  simp only [logisticSample, hidden_linear]

end Tests.OnlineHiddenScoreCanary
