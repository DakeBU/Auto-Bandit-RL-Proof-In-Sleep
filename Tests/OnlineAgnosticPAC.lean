import BanditRLProof.OnlineAgnosticPAC
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineAgnosticPACCanary

open BanditRL.OnlineRisk

def hitLoss (x z : Bool) : ℝ := if x = z then 0 else 1

theorem hit_section (x : Bool) : Measurable (hitLoss x) := measurable_of_countable _

theorem hit_cap (x z : Bool) : hitLoss x z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold hitLoss
  split <;> simp

theorem no_attainment (y : ℝ) :
    ¬excessRisk (Measure.dirac ()) (fun (x : ℝ) (_ : Unit) => Real.exp x) y ≤ 0 := by
  let f := fun (x : ℝ) (_ : Unit) => Real.exp x
  let ρ := Measure.dirac ()
  have e (x : ℝ) : population ρ f x = Real.exp x := by simp [population, ρ, f]
  have b : BddBelow (Set.range (population ρ f)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨x,rfl⟩
    rw [e]
    exact (Real.exp_pos x).le
  intro h
  have a := (excess_iff ρ f b y 0).mp h (y-1)
  rw [e, e, add_zero, Real.exp_le_exp] at a
  linarith

theorem irreducible :
    sInf (Set.range (population (dataLaw ![false,true]) hitLoss)) = 1/2 := by
  rw [finite_floor]
  have h (x : Bool) : population (dataLaw ![false,true]) hitLoss x = 1/2 := by
    rw [risk_under_data _ hit_section]
    cases x <;> norm_num [sampleRisk, empirical, Fin.sum_univ_succ, hitLoss]
  obtain ⟨u,_,hu⟩ := (univ : Finset Bool).exists_mem_eq_inf' univ_nonempty
    (population (dataLaw ![false,true]) hitLoss)
  exact hu.trans (h u)

theorem gap_at_positive_floor (x : Bool) :
    excessRisk (dataLaw ![false,true]) hitLoss x = 0 := by
  rw [excessRisk, irreducible, risk_under_data _ hit_section]
  cases x <;> norm_num [sampleRisk, empirical, Fin.sum_univ_succ, hitLoss]

end Tests.OnlineAgnosticPACCanary
