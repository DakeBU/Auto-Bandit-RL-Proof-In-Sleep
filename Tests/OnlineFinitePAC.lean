import BanditRLProof.OnlineFinitePAC
import Tests.OnlineAgnosticPAC
import Tests.OnlineEmpiricalWinner
import Tests.OnlineSampleBudget
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineFinitePACCanary

open BanditRL.OnlineRisk Tests.OnlineAgnosticPACCanary Tests.OnlineEmpiricalWinnerCanary Tests.OnlineSampleBudgetCanary

theorem all_binary_laws (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    let n := finiteSampleBudget (Fintype.card Bool) (1/4) (1/8)
    1 - 1/8 ≤ (Measure.pi (fun _ : Fin n => ρ)).real
      {z | excessRisk ρ hitLoss (empiricalWinner hitLoss n z) ≤ 1/4} :=
  (winner_accuracy hitLoss hit_section hit_cap (1/4) (1/8) (by norm_num) (by norm_num)
    (by norm_num) ρ _ le_rfl).2

theorem constant_predictions : realAgnosticPAC hitLoss :=
  finite_agnostic hitLoss hit_section hit_cap

theorem repeated_hypothesis :
    realAgnosticPAC (fun (_ : Fin 7) (_ : Bool) => (1 : ℝ)) :=
  finite_agnostic _ (fun _ => measurable_const) (by simp)

theorem lone_decision {D : Type*} [MeasurableSpace D] (g : D → ℝ) (hg : Measurable g)
    (h : ∀ z, g z ∈ Set.Icc 0 1) : realAgnosticPAC (fun (_ : Unit) z => g z) :=
  finite_agnostic _ (fun _ => hg) (fun _ => h)

end Tests.OnlineFinitePACCanary
