import BanditRLProof.RL.PlanningValue

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.SweepCanary

def loop : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) measurable_const

instance : IsMarkovKernel loop := by unfold loop; infer_instance

def r (x : Unit × Bool) : ℝ := if x.2 then 1 else 0
def truth (x : Unit × Bool) : ℝ := r x + 1
def tie : Unit × Bool → ℝ := fun _ => 3/2
def bad : Unit → Bool := fun _ => false

theorem sharp :
    let π := Kernel.deterministic bad (measurable_of_countable bad)
    greedyFor tie bad ∧ ‖tie - topQ loop r (1/2)‖ = 1/2 ∧
    topV loop r (1/2) () - stateValue loop π r (1/2) () = 2 ∧
    topV loop r (1/2) () - stateValue loop π r (1/2) () =
      2 * ‖tie - topQ loop r (1/2)‖ / (1-1/2) := by
  intro π
  have hr (x) : r x ∈ Set.Icc 0 1 := by unfold r; split <;> simp
  have c : Candidate loop r (1/2) (fun _ => 2) truth (fun _ => true) := by
    refine ⟨⟨2,fun _ => by norm_num⟩,⟨2,?_⟩,?_,?_,?_⟩
    · intro x
      unfold truth r
      split <;> norm_num
    · intro x
      simp only [integral_const,probReal_univ,one_smul,truth]
      ring
    · intro s
      norm_num [truth,r]
    · intro s a
      cases a <;> norm_num [truth,r]
  obtain ⟨hu,hv,_⟩ := c.identify hr (by norm_num) (by norm_num)
  have he : ‖tie - truth‖ = 1/2 := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
      rintro ⟨_,a⟩
      cases a <;> norm_num [tie,truth,r,Real.norm_eq_abs]
    · have h := norm_le_pi_norm (tie-truth) ((),false)
      norm_num [tie,truth,r,Real.norm_eq_abs] at h
      exact h
  have hzero : stateValue loop π r (1/2) () = 0 := by
    have h := (deterministic_consistency loop bad hr (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num) ()).trans ((stationary_consistency loop π hr (by norm_num) (by norm_num)).2 _)
    change stateValue loop π r (1/2) () = 0 + (1/2) *
      ∫ s, stateValue loop π r (1/2) s ∂loop ((),bad ()) at h
    have hd : loop ((),bad ()) = Measure.dirac () := by
      simp only [loop,Kernel.deterministic_apply]
    rw [hd,integral_dirac] at h
    linarith
  rw [hu,hv,he,hzero]
  exact ⟨fun _ _ => le_rfl,rfl,by norm_num,by norm_num⟩

theorem first_sweep :
    greedyFor (sweep loop r (1/2) 0) bad ∧
    ∀ f, greedyFor (sweep loop r (1/2) 1) f → f () = true := by
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro f hf
  have h := hf () true
  cases h' : f () with
  | false =>
    rw [h'] at h
    simp only [sweep,backup,r,if_true,Bool.false_eq_true,if_false,loop,
      Kernel.deterministic_apply,integral_dirac] at h
    linarith
  | true => rfl

example : 2 * ((0:ℝ)^0 * (1-0)⁻¹) / (1-0) ≤ 2 := by
  apply sweep_threshold (by norm_num) (by norm_num) (by norm_num)
  norm_num

#print axioms sharp
#print axioms first_sweep
end Tests.SweepCanary

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.SweepCanary

def estimate (x : Unit × Bool) : ℝ := r x + 99/100

theorem stop :
    let f : Unit → Bool := fun _ => true
    let π := Kernel.deterministic f (measurable_of_countable f)
    ‖estimate - backup loop r (1/2) estimate‖ = 1/200 ∧
    ∀ s, topV loop r (1/2) s - 1/50 ≤ stateValue loop π r (1/2) s := by
  intro f π
  have hr (x) : r x ∈ Set.Icc 0 1 := by unfold r; split <;> simp
  have hf : greedyFor estimate f := by
    intro s a
    cases a <;> norm_num [estimate,r,f]
  have m (s : Unit) : maxValue estimate s = 199/100 := by
    have h : maxValue estimate s = estimate (s,f s) :=
      le_antisymm (ciSup_le (hf s))
        (le_ciSup (Set.finite_range (fun a => estimate (s,a))).bddAbove (f s))
    rw [h]
    norm_num [estimate,r,f]
  have gap (x : Unit × Bool) :
      ‖(estimate - backup loop r (1/2) estimate) x‖ = 1/200 := by
    rw [Pi.sub_apply,backup,show maxValue estimate = fun _ => 199/100 from funext m]
    simp only [integral_const,probReal_univ,one_smul,estimate,Real.norm_eq_abs]
    rw [show r x + 99/100 - (r x + 1/2 * (199/100)) = -(1/200 : ℝ) by ring]
    norm_num
  have e : ‖estimate - backup loop r (1/2) estimate‖ = 1/200 := by
    exact le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).mpr (fun x => (gap x).le))
      ((gap ((),true)).symm.le.trans (norm_le_pi_norm _ _))
  refine ⟨e,fun s => ?_⟩
  have h := residual_certificate loop r (1/2) hr (by norm_num) (by norm_num) estimate f hf s
  rw [e,show 2 * (1/200 : ℝ) / (1-1/2) = 1/50 by norm_num] at h
  exact h

#print axioms stop
end Tests.SweepCanary
