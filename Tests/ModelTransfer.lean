import BanditRLProof.RL.ModelTransfer
import Tests.PlanningValue

open Matrix MeasureTheory ProbabilityTheory Finset BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.TransferCanary

def flip : Kernel (Bool × Unit) Bool :=
  Kernel.deterministic (fun x => !x.1) (measurable_of_countable _)
def reset : Kernel (Bool × Unit) Bool :=
  Kernel.deterministic (fun _ => false) measurable_const
def act : Kernel Bool Unit := Kernel.deterministic (fun _ => ()) measurable_const
instance : IsMarkovKernel flip := by unfold flip; infer_instance
instance : IsMarkovKernel reset := by unfold reset; infer_instance
instance : IsMarkovKernel act := by unfold act; infer_instance
def pay (x : Bool × Unit) : ℝ := if x.1 then 1 else 0

theorem asymmetric :
    let v := stateValue flip act pay (1/2)
    let u := rowShift flip reset v
    let w := (1 - (1/2:ℝ) • policyMatrix reset act)⁻¹ *ᵥ u
    u (false,()) = 2/3 ∧ u (true,()) = 0 ∧
    w (false,()) = 4/3 ∧ w (true,()) = 2/3 ∧
    actionValue flip act pay (1/2) - actionValue reset act pay (1/2) = (1/2:ℝ) • w := by
  intro v u w
  have hr (x) : pay x ∈ Set.Icc 0 1 := by unfold pay; split <;> simp
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨hv,hq⟩ := stationary_consistency flip act hr hγ hlt
  have eq (s : Bool) : v s = pay (s,()) + 1/2 * v (!s) := by
    unfold v
    have ha (s) : act s = Measure.dirac () := by rw [act,Kernel.deterministic_apply]
    have hp (x) : flip x = Measure.dirac (!x.1) := by rw [flip,Kernel.deterministic_apply]
    rw [hv s,ha,integral_dirac,hq,hp,integral_dirac]
  have he := eq false
  have ht := eq true
  norm_num [pay] at he ht
  have a : u (false,()) = 2/3 := by
    change (∫ s, v s ∂flip (false,())) - (∫ s, v s ∂reset (false,())) = 2/3
    rw [flip,reset,Kernel.deterministic_apply,Kernel.deterministic_apply,integral_dirac,integral_dirac]
    change v true - v false = 2/3
    linarith
  have b : u (true,()) = 0 := by
    change (∫ s, v s ∂flip (true,())) - (∫ s, v s ∂reset (true,())) = 0
    rw [flip,reset,Kernel.deterministic_apply,Kernel.deterministic_apply,integral_dirac,integral_dirac]
    exact sub_self _
  have hw := (fixedPoint_iff_resolvent (policyMatrix_stochastic reset act) hγ hlt u w).mpr rfl
  have step (x) : w x = u x + 1/2 * w (false,()) := by
    have h := congrFun hw x
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,policyMatrix_action,reset,Kernel.deterministic_apply,
      integral_dirac,act,Kernel.deterministic_apply,integral_dirac] at h
    exact h
  exact ⟨a,b,by linarith only [step (false,()),a],by linarith only [step (true,()),step (false,()),a,b],
    simulation flip reset pay (1/2) act hr hγ hlt⟩

theorem zero_tolerance :
    ‖topQ reset pay (1/2) - topQ reset pay (1/2)‖ ≤ 0 := by
  have hr (x) : pay x ∈ Set.Icc 0 1 := by unfold pay; split <;> simp
  exact (transfer_results reset reset pay (1/2) 0 hr (by norm_num) (by norm_num)
    le_rfl (by intro x; simp)).2.1

end Tests.TransferCanary
end

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SweepCanary
noncomputable section
namespace Tests.TransferZero

theorem first_action :
    let π := Kernel.deterministic bad (measurable_of_countable bad)
    let ρ := Kernel.deterministic (fun _ : Unit => true) measurable_const
    actionValue loop π r 0 = topQ loop r 0 ∧
    ‖actionValue loop π r 0 - topQ loop r 0‖ ≤ 2 * (0:ℝ) ∧
    stateValue loop π r 0 () = 0 ∧ stateValue loop ρ r 0 () = 1 := by
  intro π ρ
  have hr (x) : r x ∈ Set.Icc 0 1 := by unfold r; split <;> simp
  have q (σ : Kernel Unit Bool) [IsMarkovKernel σ] : actionValue loop σ r 0 = r := by
    funext x
    rw [(stationary_consistency loop σ hr le_rfl zero_lt_one).2 x,zero_mul,add_zero]
  obtain ⟨v,z,f,c⟩ := candidate_exists loop hr le_rfl zero_lt_one
  have hp : actionValue loop π r 0 = topQ loop r 0 := by
    rw [q,(c.identify hr le_rfl zero_lt_one).1,← funext (c.stationary_action hr le_rfl zero_lt_one),q]
  have hv := (stationary_consistency loop π hr le_rfl zero_lt_one).1 ()
  have hw := (stationary_consistency loop ρ hr le_rfl zero_lt_one).1 ()
  rw [q,show π () = Measure.dirac false by unfold π; rw [Kernel.deterministic_apply]; rfl,integral_dirac] at hv
  rw [q,show ρ () = Measure.dirac true by unfold ρ; rw [Kernel.deterministic_apply],integral_dirac] at hw
  have transfer := (transfer_results loop loop r 0 0 hr le_rfl zero_lt_one le_rfl
    (by intro x; simp)).2.2 π hp
  exact ⟨hp,transfer,hv,hw⟩

end Tests.TransferZero
end
