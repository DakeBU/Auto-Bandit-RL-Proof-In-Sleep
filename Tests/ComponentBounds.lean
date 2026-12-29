import BanditRLProof.RL.ComponentBounds

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.CompareCanary

def next (b : Bool) (a : Bool) := if a == b then true else false
def env (b : Bool) : Kernel (Bool × Bool) Bool :=
  Kernel.deterministic (fun x => next b x.2) (measurable_of_countable _)
instance (b : Bool) : IsMarkovKernel (env b) := by unfold env; infer_instance
def pay (x : Bool × Bool) : ℝ := if x.1 then 1 else 0
def v (s : Bool) : ℝ := if s then 2 else 1
def q (b : Bool) (x : Bool × Bool) : ℝ := pay x + 1/2 * v (next b x.2)

private theorem valid (x) : pay x ∈ Set.Icc 0 1 := by unfold pay; split <;> simp

theorem opposite (b : Bool) :
    topV (env b) pay (1/2) = v ∧ topQ (env b) pay (1/2) = q b ∧
    stateValue (env b) (Kernel.deterministic (fun _ => b) measurable_const) pay (1/2) =
      topV (env b) pay (1/2) := by
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  have c : Candidate (env b) pay (1/2) v (q b) (fun _ => b) := by
    refine ⟨⟨2,?_⟩,⟨2,?_⟩,?_,?_,?_⟩
    · intro s; cases s <;> norm_num [v]
    · rintro ⟨s,a⟩
      cases s <;> cases a <;> cases b <;> norm_num [q,pay,next,v]
    · intro x; rw [env,Kernel.deterministic_apply,integral_dirac]; rfl
    · intro s; cases s <;> norm_num [q,pay,next,v]
    · intro s a; cases s <;> cases a <;> cases b <;> norm_num [q,pay,next,v]
  obtain ⟨hq,hv,_⟩ := c.identify valid hγ hlt
  refine ⟨hv,hq,?_⟩
  funext s
  rw [hv]
  exact (deterministic_consistency (env b) (fun _ => b) valid hγ hlt s).trans
    ((c.stationary_action valid hγ hlt _).trans (c.best s))

theorem strict_bounds :
    let x := (false,true)
    let d := topQ (env true) pay (1/2) - topQ (env false) pay (1/2)
    let w := propagatedShift (env true) (env false) (1/2) (topV (env true) pay (1/2))
    let f : Bool → Bool := fun _ => true
    let g : Bool → Bool := fun _ => false
    w g ≤ d ∧ d ≤ w f ∧ w g x = 0 ∧ d x = 1/2 ∧ w f x = 1 := by
  intro x d w f g
  obtain ⟨hu,hl⟩ := component_bounds (env true) (env false) pay (1/2)
    inferInstance valid (by norm_num) (by norm_num) f g (opposite true).2.2 (opposite false).2.2
  refine ⟨hl,hu,?_,?_,?_⟩
  · have e (s a : Bool) := shift_step (env true) (env false) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (topV (env true) pay (1/2)) g (s,a)
    have h := e false true
    have k := e false false
    have j := e true false
    unfold w x
    rw [(opposite true).1] at h k j ⊢
    norm_num [rowShift,g,env,Kernel.deterministic_apply,integral_dirac,next,v] at h k j ⊢
    linarith only [h,k,j]
  · norm_num [d,x,(opposite true).2.1,(opposite false).2.1,q,pay,v,next]
  · have h := shift_step (env true) (env false) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) (topV (env true) pay (1/2)) f (false,true)
    unfold w x
    rw [(opposite true).1] at h ⊢
    norm_num [rowShift,f,env,Kernel.deterministic_apply,integral_dirac,next,v] at h ⊢
    linarith only [h]

end Tests.CompareCanary
end
