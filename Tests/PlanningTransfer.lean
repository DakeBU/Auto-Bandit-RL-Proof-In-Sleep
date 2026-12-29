import BanditRLProof.RL.PlanningTransfer
import Tests.ComponentBounds

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.CompareCanary
noncomputable section
namespace Tests.BridgeCanary

def reward (x : Bool × Bool) := pay x / 1024
private theorem valid (x) : reward x ∈ Set.Icc 0 1 := by
  unfold reward pay
  split <;> norm_num
private theorem disc : (0:ℝ) ≤ 1/2 := by norm_num
private theorem lt : (1:ℝ)/2 < 1 := by norm_num

private theorem solution (b : Bool) :
    topV (env b) reward (1/2) = (fun s => v s / 1024) ∧
    topQ (env b) reward (1/2) = (fun x => q b x / 1024) ∧
    stateValue (env b) (Kernel.deterministic (fun _ => b) measurable_const) reward (1/2) =
      topV (env b) reward (1/2) := by
  have c : Candidate (env b) reward (1/2) (fun s => v s / 1024)
      (fun x => q b x / 1024) (fun _ => b) := by
    refine ⟨⟨2,?_⟩,⟨2,?_⟩,?_,?_,?_⟩
    · intro s; cases s <;> norm_num [v]
    · rintro ⟨s,a⟩
      cases s <;> cases a <;> cases b <;> norm_num [q,pay,next,v]
    · intro x; rw [env,Kernel.deterministic_apply,integral_dirac]; unfold reward q; ring
    · intro s; cases s <;> norm_num [q,pay,next,v]
    · intro s a; cases s <;> cases a <;> cases b <;> norm_num [q,pay,next,v]
  obtain ⟨hq,hv,_⟩ := c.identify valid disc lt
  refine ⟨hv,hq,?_⟩
  funext s
  rw [hv]
  exact (deterministic_consistency (env b) (fun _ => b) valid disc lt s).trans
    ((c.stationary_action valid disc lt _).trans (c.best s))

theorem exact_check (b : Bool) :
    directionalCheck (env b) (env (!b)) (1/2) (1/32768) (topV (env b) reward (1/2)) := by
  rintro ⟨s,a⟩
  rw [(solution b).1]
  cases a <;> cases b <;>
    norm_num [rowVariance,rowShift,env,Kernel.deterministic_apply,integral_dirac,next,v]

theorem suboptimal :
    let err := ‖evalQ (env true) reward (1/2) (fun _ => false) - topQ (env true) reward (1/2)‖
    1/2048 ≤ err ∧ err ≤ 13/16 := by
  intro err
  have a := planning_bridge_results (env true) (env false) reward (1/2) (1/32768)
    inferInstance valid disc lt (by norm_num) (by norm_num) (exact_check true) (exact_check false)
    (fun _ => false) (solution false).2.2
  constructor
  · let w := evalQ (env true) reward (1/2) (fun _ => false)
    have e : w (false,false) = 0 := by
      have t := fixed_policy_step (env true) valid disc lt (fun _ => false) (false,false)
      norm_num [env,Kernel.deterministic_apply,integral_dirac,next,reward,pay] at t
      norm_num [w,env,next]
      linarith only [t]
    have k := norm_le_pi_norm (w - topQ (env true) reward (1/2)) (false,false)
    apply le_trans _ k
    rw [Pi.sub_apply,e,(solution true).2.1,Real.norm_eq_abs]
    norm_num [q,pay,next,v]
  · apply a.trans
    have h : Real.sqrt (((1-1/2:ℝ)⁻¹)^3 * (1/32768)) = 1/64 := by
      rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/64)]
      norm_num
    rw [h]
    norm_num

end Tests.BridgeCanary
