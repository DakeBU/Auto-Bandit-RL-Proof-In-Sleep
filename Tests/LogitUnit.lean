import BanditRLProof.RL.LogitUnit
import Tests.VisitLower
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LogitUnitCanary

open BanditRLProof.PolicyGradient Tests.VisitLowerCanary

theorem perturb_self :
    logitUnit false true false true = 1 := by simp [logitUnit]

theorem perturb_other :
    logitUnit true true false true = 0 := by simp [logitUnit]

theorem self_partial :
    HasDerivAt (fun t : ℝ => Real.log
      (softmaxProbability ((tableZero + t • logitUnit false true) false) true)) (1/2) 0 := by
  convert logit_log_derivative tableZero false true false true using 1
  norm_num [balanced_coin]

theorem other_action :
    supportedScore softmaxTable tableZero (false,false) (logitUnit false true) = -(1/2) := by
  rw [logit_score]
  norm_num [balanced_coin]

theorem other_state :
    supportedScore softmaxTable tableZero (true,true) (logitUnit false true) = 0 := by
  rw [logit_score]
  simp

theorem single_score (θ : Unit → Unit → ℝ) :
    supportedScore softmaxTable θ ((),()) (logitUnit () ()) = 0 := by
  have h : softmaxProbability (θ ()) () = 1 := by simpa using softmaxProbability_sum (θ ())
  simp [logit_score,h]

theorem tilted_score :
    let θ := fun (_ : Unit) b => if b then Real.log 3 else 0
    supportedScore softmaxTable θ ((),true) (logitUnit () true) = 1/4 := by
  intro θ
  rw [logit_score]
  norm_num [θ,softmaxProbability,softmaxDenominator,Fintype.sum_bool,Real.exp_log]

end Tests.LogitUnitCanary
