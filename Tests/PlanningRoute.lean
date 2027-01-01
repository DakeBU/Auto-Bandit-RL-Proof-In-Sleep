import BanditRLProof.RL.PlanningDual

/- A local downstream user. Given candidate tables, check both the value
certificate and the cost of keeping the initial policy. -/
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.RouteCheck

def move : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic Prod.snd measurable_snd
instance : IsMarkovKernel move := by unfold move; infer_instance

def reward (x : Bool × Bool) : ℝ :=
  if x.1 then (if x.2 then 1 else 0) else (if x.2 then 1/4 else 1/2)
def v (s : Bool) : ℝ := if s then 2 else 5/4
def slow (x : Bool × Bool) : ℝ := if x = (false,false) then 1 else 0
def fast (x : Bool × Bool) : ℝ := if x.2 then 1/2 else 0
def bad (x : Bool × Bool) : ℝ := if x = (false,true) then 1 else 0
def pick (a : Bool) : Kernel Bool Bool :=
  Kernel.deterministic (fun _ => a) measurable_const
instance (a : Bool) : IsMarkovKernel (pick a) := by unfold pick; infer_instance
abbrev start := Measure.dirac false

theorem valid : inPoly move (1/2) start slow ∧ inPoly move (1/2) start fast := by
  constructor <;> constructor
  all_goals
    first
    | rintro ⟨s,a⟩; cases s <;> cases a <;> norm_num [slow,fast]
    | intro s; cases s <;> norm_num [visits,incoming,start,move,Kernel.deterministic_apply,
        Measure.real,Fintype.sum_prod_type,Fintype.sum_bool,slow,fast]

theorem policies : planMass move (1/2) start (pick false) = slow ∧
    planMass move (1/2) start (pick true) = fast := by
  constructor
  · apply flow_identify move _ (by norm_num) (by norm_num) valid.1
    intro s a
    cases s <;> cases a <;> norm_num [visits,slow,Fintype.sum_bool,pick,
      Kernel.deterministic_apply,Measure.real]
  · apply flow_identify move _ (by norm_num) (by norm_num) valid.2
    intro s a
    cases s <;> cases a <;> norm_num [visits,fast,Fintype.sum_bool,pick,
      Kernel.deterministic_apply,Measure.real]

theorem impossible : (∀ x, 0 ≤ bad x) ∧ (∑ x, bad x) = 1 ∧
    ¬ ∃ π : Kernel Bool Bool, ∃ _ : IsMarkovKernel π, planMass move (1/2) start π = bad := by
  refine ⟨fun x => by unfold bad; split <;> norm_num,?_,?_⟩
  · norm_num [bad,Fintype.sum_prod_type,Fintype.sum_bool]
  · rw [← poly_iff move (by norm_num) (by norm_num)]
    intro h
    have e := h.2 false
    norm_num [visits,incoming,start,move,Kernel.deterministic_apply,
      Measure.real,Fintype.sum_prod_type,Fintype.sum_bool,bad] at e

theorem decision :
    IsGreatest {z | ∃ d, inPoly move (1/2) start d ∧ z = score reward (1/2) d} (5/4) ∧
    score reward (1/2) fast - score reward (1/2) slow = 1/4 ∧
    topV move reward (1/2) false = 5/4 := by
  have hv : primalFeasible move reward (1/2) v := by
    intro s a
    cases s <;> cases a <;>
      norm_num [reward,v,move,Kernel.deterministic_apply,integral_dirac]
  have cost (w : Bool → ℝ) : primalCost start w = w false := by
    simp [primalCost,start,Measure.real]
  have reward_ok (x) : reward x ∈ Set.Icc 0 1 := by
    rcases x with ⟨s,a⟩
    cases s <;> cases a <;> norm_num [reward]
  have hf : score reward (1/2) fast = 5/4 := by
    norm_num [score,reward,fast,Fintype.sum_prod_type,Fintype.sum_bool]
  have best : IsGreatest {z | ∃ d, inPoly move (1/2) start d ∧ z = score reward (1/2) d} (5/4) := by
    refine ⟨⟨fast,valid.2,hf.symm⟩,?_⟩
    rintro _ ⟨d,hd,rfl⟩
    have gap := gap_identity (r := reward) move (by norm_num) hd v
    rw [cost,show v false = 5/4 by rfl] at gap
    rw [← sub_nonneg,gap]
    exact div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (hd.1 x)
      (sub_nonneg.mpr (hv x.1 x.2))) (by norm_num)
  refine ⟨best,?_,?_⟩
  · rw [hf]
    norm_num [score,reward,slow,Fintype.sum_prod_type,Fintype.sum_bool]
  · rw [← cost (topV move reward (1/2))]
    exact (dual_optimum move reward_ok (by norm_num) (by norm_num) start).unique best

#print axioms policies
#print axioms impossible
#print axioms decision
end Tests.RouteCheck
