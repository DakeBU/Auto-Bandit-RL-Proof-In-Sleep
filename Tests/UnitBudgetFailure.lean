import BanditRLProof.RL.UnitBudgetFailure

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.UnitBudgetFailureCanary

theorem unit_model_witness :
  let M : Model Unit Unit :=
    { zeroStage with
      r := fun _ _ => 1
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨zero_le_one,le_rfl⟩ }
  let q := fun (g : Bool) (_ : ℕ) (_ : Unit × Unit) => if g then (1:ℝ) else -1
  let π := fun (_ : Bool) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  valueBudgets M μ 1 1 q π 2 :=
  unit_budget_failure.2.2.2.2.2.1

theorem extra_coordinates_fail :
  let M : Model Unit Unit :=
    { zeroStage with
      r := fun _ _ => 1
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨zero_le_one,le_rfl⟩ }
  let q := fun (g : Bool) (_ : ℕ) (_ : Unit × Unit) => if g then (1:ℝ) else -1
  let π := fun (_ : Bool) (_ : ℕ) (_ : Unit) => ()
  let μ := Measure.dirac ()
  ¬ ∃ X W : Bool → EuclideanSpace ℝ (Fin 17),
    factors (fun f g => vError M μ 1 0 (π f) (π g) (q g)) X W 1 1 :=
  unit_budget_failure.2.2.2.2.2.2 17

end Tests.UnitBudgetFailureCanary
