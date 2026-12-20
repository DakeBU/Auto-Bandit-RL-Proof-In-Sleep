import BanditRLProof.RL.PlanningFlow
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.FlowCanary

def stay : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.fst measurable_fst
instance : IsMarkovKernel stay := by unfold stay; infer_instance
def tab (x : Bool × Bool) : ℝ := if x.1 then 0 else if x.2 then 3/4 else 1/4

theorem feasible (γ : ℝ) : inPoly stay γ (Measure.dirac false) tab := by
  constructor
  · rintro ⟨s,a⟩
    cases s <;> cases a <;> norm_num [tab]
  · intro s
    cases s <;> norm_num [visits,incoming,stay,Kernel.deterministic_apply,Measure.real,
      Fintype.sum_prod_type, Fintype.sum_bool,tab]

def tweak (π : Kernel Bool Bool) (a : Bool) : Kernel Bool Bool :=
  ⟨fun s => if s then Measure.dirac a else π false,measurable_of_countable _⟩

instance (π : Kernel Bool Bool) [IsMarkovKernel π] (a : Bool) : IsMarkovKernel (tweak π a) :=
  ⟨by intro s; change IsProbabilityMeasure (if s then Measure.dirac a else π false)
      cases s <;> simp <;> infer_instance⟩

theorem two_laws :
    ∃ π : Kernel Bool Bool, ∃ _ : IsMarkovKernel π,
      (π false).real {true} = 3/4 ∧ tweak π false ≠ tweak π true ∧
      ∀ a, planMass stay (1/2) (Measure.dirac false) (tweak π a) = tab ∧
        planMass stay 0 (Measure.dirac false) (tweak π a) = tab := by
  obtain ⟨π,hπ,hw⟩ := disintegrate_table tab (feasible 0).1
  refine ⟨π,hπ,?_,?_,?_⟩
  · have h := hw false true
    norm_num [visits,Fintype.sum_bool,tab] at h
    exact h.symm
  · intro he
    have h := congrArg (fun k : Kernel Bool Bool => (k true).real {false}) he
    change (Measure.dirac false).real {false} = (Measure.dirac true).real {false} at h
    simp [Measure.real] at h
  · intro a
    have hr (s b : Bool) : tab (s,b) = visits tab s * (tweak π a s).real {b} := by
      cases s
      · exact hw false b
      · simp [visits,tab]
    exact ⟨flow_identify stay (tweak π a) (by norm_num) (by norm_num) (feasible (1/2)) hr,
      flow_identify stay (tweak π a) le_rfl zero_lt_one (feasible 0) hr⟩

#print axioms two_laws
end Tests.FlowCanary
