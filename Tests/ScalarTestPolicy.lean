import BanditRLProof.RL.ScalarTestPolicy
import Tests.ScalarProbe
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.ScalarTestPolicyCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarProbeCanary

theorem negative_exit : rawBalance 1 (fun i => if i=0 then -3/4 else -1/2) 3 = -5/4 := by
  norm_num [rawBalance,stoppedAdd]

theorem wrong_endpoint :
    (1/4:ℝ)*1 - (1/4)*scalarAction (-3) (-3) 1 1 1 = 1 := by
  rw [signed_lower]
  norm_num

theorem correct_endpoint :
    (1/4:ℝ)*1 ≤ (1/4)*scalarAction (-3) (-3) 1 1 (-1) :=
  successful_choice (1/4) (-3) (-3) 1 1 1 (-1) (-1)
    (by norm_num) le_rfl (by norm_num) le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem wrong_bound :
    (1/4:ℝ)*1 - (1/4)*scalarAction (-3) (-3) 1 1 1 ≤
      lossCeiling 1 |(1/4:ℝ)*(-3)| ((-1)*1) :=
  choice_loss (1/4) (-3) (-3) 1 1 1 1 (-1) (by norm_num) le_rfl
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem ties_cost_zero (s : ℝ) :
    (0:ℝ)*1 - 0*scalarAction (-3) (-3) 1 1 s ≤ lossCeiling 1 |(0:ℝ)*(-3)| (1*s) :=
  choice_loss 0 (-3) (-3) 1 1 1 s 1 (by norm_num) le_rfl
    (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem measured_decision {Ω : Type*} [MeasurableSpace Ω] (r : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (i : ℕ) :
    Measurable (fun ω => scalarAction (-3) (-3) 1 1 (rawBalance 1 (fun t => r t ω) i)) :=
  (choice_measurable (-3) (-3) 1 1).comp (balance_measurable 1 r hr i)

end Tests.ScalarTestPolicyCanary
