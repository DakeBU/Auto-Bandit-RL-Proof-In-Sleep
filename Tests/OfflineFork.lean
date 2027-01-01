import BanditRLProof.RL.OfflineFork
import BanditRLProof.RL.EmpiricalDeviation
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
open BanditRLProof.DiscountedRL.OfflineFork
namespace Tests.OfflineForkCanary

theorem empty_data : observations true 0 = observations false 0 :=
  (identical_data 0).1

theorem opposite_actions (m : Bool) (x : Fin 3 × Bool) :
    payoff m (nextState x,!x.2) = payoff m x := locked _ _ _

theorem no_log (A : (Fin 0 → Row) → Unit → Policy (Fin 3) Bool) :
    1 ≤ max (risk (Measure.dirac ()) (3/4) 0 (fun d ω _ => A d ω) true)
      (risk (Measure.dirac ()) (3/4) 0 (fun d ω _ => A d ω) false) := by
  have h := single_output (Measure.dirac ()) (3/4) 0 A (by norm_num) (by norm_num)
    (fun _ _ => measurable_of_countable _)
  norm_num at h
  exact le_max_iff.mpr h

theorem fair_guess (m : Bool) :
    risk fairBit (3/4) 1000 (fun _ b _ => fixedRule (fun _ => b)) m = 1 := by
  rw [fair_risk fairBit fair_mass (by norm_num) (by norm_num)]
  norm_num

end Tests.OfflineForkCanary
