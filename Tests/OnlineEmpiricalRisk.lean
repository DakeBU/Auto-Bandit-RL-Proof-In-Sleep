import BanditRLProof.OnlineEmpiricalRisk
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineEmpiricalRiskCanary

open BanditRL.OnlineRisk

def miss (x z : Bool) : ℝ := if x = z then 0 else 1

theorem miss_section (x : Bool) : Measurable (miss x) := measurable_of_countable _

theorem miss_bound (x z : Bool) : miss x z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold miss
  split <;> simp

theorem three_observations :
    population (dataLaw ![true, true, false]) miss true = 1/3 ∧
    population (dataLaw ![true, true, false]) miss false = 2/3 := by
  rw [risk_under_data _ miss_section, risk_under_data _ miss_section]
  norm_num [sampleRisk, empirical, Fin.sum_univ_succ, miss]

theorem tied_sample :
    sampleRisk miss ![true, false] true = 1/2 ∧ sampleRisk miss ![true, false] false = 1/2 := by
  norm_num [sampleRisk, empirical, Fin.sum_univ_succ, miss]

theorem tie_cost :
    let r := fun x : Bool => if x then (1:ℝ) else 0
    let a := sampleRisk miss ![true, false]
    (∀ x ∈ univ, |r x - a x| ≤ 1/2) ∧
    (∀ x ∈ univ, a true ≤ a x) ∧ r true = r false + 2 * (1/2) ∧ r false + 1/2 < r true := by
  intro r a
  have h (x) : a x = 1/2 := by
    cases x
    · exact tied_sample.2
    · exact tied_sample.1
  simp only [h]
  norm_num [r, Bool.forall_bool]

theorem exact_transfer (a : Bool → ℝ) (y : Bool) (hy : ∀ x, a y ≤ a x) :
    a y ≤ univ.inf' univ_nonempty a := by
  simpa using (minimizer_transfer univ univ_nonempty a a 0 (by simp)).2 y (mem_univ _)
    (fun x _ => hy x)

theorem tied_but_worse :
    let ρ := dataLaw ![true, true, true, false]
    sampleRisk miss ![true, false] false = sampleRisk miss ![true, false] true ∧
      population ρ miss false = population ρ miss true + 1/2 := by
  intro ρ
  refine ⟨tied_sample.2.trans tied_sample.1.symm, ?_⟩
  unfold ρ
  rw [risk_under_data _ miss_section, risk_under_data _ miss_section]
  norm_num [sampleRisk, empirical, Fin.sum_univ_succ, miss]

end Tests.OnlineEmpiricalRiskCanary
