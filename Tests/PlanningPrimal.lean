import BanditRLProof.RL.PlanningPrimal
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.PrimalCanary

def stay : Kernel (Bool × Unit) Bool :=
  Kernel.deterministic Prod.fst measurable_fst
instance : IsMarkovKernel stay := by unfold stay; infer_instance
def slack (s : Bool) : ℝ := if s then 1 else 0

theorem two_optimizers :
    let μ : Measure Bool := Measure.dirac false
    let F := primalFeasible stay 0 (1/2)
    F 0 ∧ F slack ∧ (0 : Bool → ℝ) ≠ slack ∧
    primalCost μ 0 = primalCost μ slack ∧
    IsLeast {z | ∃ v, F v ∧ z = primalCost μ v} (primalCost μ slack) := by
  intro μ F
  have iff_nonneg (v) : F v ↔ ∀ s, 0 ≤ v s := by
    change primalFeasible stay 0 (1/2) v ↔ _
    simp only [primalFeasible,stay,Kernel.deterministic_apply,integral_dirac,Pi.zero_apply,zero_add]
    constructor
    · intro h s
      linarith [h s ()]
    · intro h s _
      linarith [h s]
  have cost (v) : primalCost μ v = v false := by
    simp [primalCost,μ,Measure.real]
  have hs := (iff_nonneg slack).mpr (by intro s; cases s <;> simp [slack])
  refine ⟨(iff_nonneg 0).mpr (by simp),hs,?_,?_,⟨_,hs,rfl⟩,?_⟩
  · intro h
    have ht := congrFun h true
    simp [slack] at ht
  · rw [cost,cost]; simp [slack]
  · rintro _ ⟨v,hv,rfl⟩
    rw [cost,cost]
    exact (iff_nonneg v).mp hv false

#print axioms two_optimizers
end Tests.PrimalCanary
