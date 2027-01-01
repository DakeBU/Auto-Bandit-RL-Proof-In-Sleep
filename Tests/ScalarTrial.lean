import BanditRLProof.RL.ScalarTrial
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarTrialCanary

open BanditRLProof.RL.FixedPrior

theorem negative_step : trialPay (-3) (-3) 1 (1/2) 0 (1/4) = -3/4 := by
  norm_num [trialPay,trialState,scalarAction]

theorem crossed_at_one : trialState (-3) (-3) 1 (1/2) 1 (1/4) = -3/4 := by
  norm_num [trialState,stoppedAdd,scalarAction]

theorem positive_step : trialPay (-3) (-3) 1 (1/2) 1 (1/4) = 1/4 := by
  norm_num [trialPay,crossed_at_one,scalarAction]

theorem frozen_balance :
    beforeSum (1/2) (trialPay (-3) (-3) 1 (1/2)) 2 (1/4) = -3/4 := by
  rw [trial_state_identity]
  norm_num [trialState,stoppedAdd,scalarAction]

theorem measurable_payment (i : ℕ) :
    Measurable (trialPay (-3) (-3) 1 (1/2) i) :=
  trial_pay_measurable _ _ _ _ _

theorem real_trial (n : ℕ) :
    compatibleLaw (Kernel.deterministic id measurable_id)
      (-3) (-3) 1 (1/2) (trialPay (-3) (-3) 1 (1/2)) n (1/4) := by
  refine trial_compatible (Set.Icc (-3:ℝ) 1) _ _ _ _ _ _ (by norm_num) (by norm_num)
    (by norm_num) ?_
  rintro z ⟨h1,h2⟩
  rw [abs_le]
  constructor <;> linarith

theorem trial_risk :
    scalarRisk (Kernel.deterministic id measurable_id) (-3) (-3) 1 (1/2)
      (trialPay (-3) (-3) 1 (1/2)) 2 (1/4) = 1 := by
  rw [scalarRisk,Kernel.deterministic_apply,integral_dirac]
  norm_num [pathRegret,Finset.sum_range_succ,trial_state_identity,trialState,stoppedAdd,
    bestEnd,scalarAction]

end Tests.ScalarTrialCanary
