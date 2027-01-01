import BanditRLProof.OnlineEmpiricalWinner
import Tests.OnlineAgnosticPAC
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineEmpiricalWinnerCanary

open BanditRL.OnlineRisk Tests.OnlineAgnosticPACCanary

theorem unique_winner : empiricalWinner hitLoss 3 ![true,true,false] = true := by
  have h := empirical_minimum hitLoss 3 ![true,true,false] true
  cases e : empiricalWinner hitLoss 3 ![true,true,false] with
  | true => rfl
  | false =>
    rw [e] at h
    norm_num [sampleRisk, empirical, Fin.sum_univ_succ, hitLoss] at h

theorem tied_risk :
    sampleRisk hitLoss ![true,false] (empiricalWinner hitLoss 2 ![true,false]) = 1/2 := by
  cases empiricalWinner hitLoss 2 ![true,false] <;>
    norm_num [sampleRisk, empirical, Fin.sum_univ_succ, hitLoss]

theorem empty_algebra (z : Fin 0 → Bool) :
    sampleRisk hitLoss z (empiricalWinner hitLoss 0 z) = 0 := by
  simp [sampleRisk, empirical]

theorem binary_output (n : ℕ) : Measurable (empiricalWinner hitLoss n) :=
  measurable_winner hitLoss hit_section n

theorem event_at_zero (n : ℕ) (ρ : Measure Bool) :
    MeasurableSet {z | excessRisk ρ hitLoss (empiricalWinner hitLoss n z) ≤ 0} :=
  measurable_error ρ hitLoss hit_section n 0

end Tests.OnlineEmpiricalWinnerCanary
