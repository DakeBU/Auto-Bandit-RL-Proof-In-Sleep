import BanditRLProof.RL.VarianceComparison
import Tests.WeightedDeviations

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.VariationCanary

def bits (b : Bool) (x : Bool × Bool) (i : Fin 2) (_ : Unit) : Bool :=
  (b && (x.1 || x.2)) || decide (i = 1)
abbrev env (b : Bool) := sampledKernel (bits b) ()
def pay (x : Bool × Bool) : ℝ := if x.1 then 1 else 0
def val (b s : Bool) : ℝ := (if s then 1 else 0) + (if b then 1 else 1/2)
def q (b : Bool) (x : Bool × Bool) : ℝ :=
  if b && !(x.1 || x.2) then 3/4 else val b x.1
def rule : Kernel Bool Bool := Kernel.deterministic (fun _ : Bool => false) measurable_const
instance : IsMarkovKernel rule := by unfold rule; infer_instance

private theorem valid (x) : pay x ∈ Set.Icc 0 1 := by unfold pay; split <;> simp
private theorem avg (b) (x) (v : Bool → ℝ) :
    (∫ s, v s ∂env b x) = (v (bits b x 0 ()) + v (bits b x 1 ())) / 2 := by
  change (∫ s, v s ∂empiricalRow (fun i => bits b x i ())) = _
  rw [row_average,Fin.sum_univ_two]
  norm_num

theorem tied (b : Bool) :
    topV (env b) pay (1/2) = val b ∧
    stateValue (env b) (Kernel.deterministic (fun _ => b) measurable_const) pay (1/2) =
      topV (env b) pay (1/2) := by
  have c : Candidate (env b) pay (1/2) (val b) (q b) (fun _ => b) := by
    refine ⟨⟨2,?_⟩,⟨2,?_⟩,?_,?_,?_⟩
    · intro s; cases s <;> cases b <;> norm_num [val]
    · rintro ⟨s,a⟩
      cases s <;> cases a <;> cases b <;> norm_num [q,val]
    · rintro ⟨s,a⟩
      rw [avg]
      cases s <;> cases a <;> cases b <;> norm_num [q,val,pay,bits]
    · intro s; cases s <;> cases b <;> norm_num [q,val]
    · intro s a; cases s <;> cases a <;> cases b <;> norm_num [q,val]
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨_,hv,_⟩ := c.identify valid hγ hlt
  refine ⟨hv,?_⟩
  funext s
  rw [hv]
  exact (deterministic_consistency (env b) (fun _ => b) valid hγ hlt s).trans
    ((c.stationary_action valid hγ hlt _).trans (c.best s))

set_option maxHeartbeats 800000 in
theorem distinct_rows :
    let x := (false,false)
    stateValue (env false) rule pay (1/2) = topV (env false) pay (1/2) ∧
    rowVariance (env false) (topV (env false) pay (1/2)) x = 1/4 ∧
    rowVariance (env true) (stateValue (env true) rule pay (1/2)) x = 4/9 ∧
    rowVariance (env true) (topV (env true) pay (1/2)) x = 1/4 := by
  intro x
  let w := stateValue (env true) rule pay (1/2)
  have step (s) : w s = pay (s,false) + 1/2 * (∫ y, w y ∂env true (s,false)) := by
    have h : w s = actionValue (env true) rule pay (1/2) (s,false) :=
      deterministic_consistency (env true) (fun _ => false) valid (by norm_num) (by norm_num) s
    rw [h,(stationary_consistency (env true) rule valid (by norm_num) (by norm_num)).2 (s,false)]
  have a := step false
  have b := step true
  norm_num [avg,pay,bits] at a b
  have hw : w true = 2 := by linarith only [b]
  have hz : w false = 2/3 := by linarith only [a,hw]
  refine ⟨(tied false).2,?_,?_,?_⟩
  · norm_num [x,(tied false).1,rowVariance,avg,bits,val]
  · change rowVariance (env true) w x = _
    norm_num [x,rowVariance,avg,bits,hw,hz]
  · norm_num [x,(tied true).1,rowVariance,avg,bits,val]

end Tests.VariationCanary
end

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary
noncomputable section
namespace Tests.VariationSampling

def draws (_ : Bool × Unit) (i : Fin 10000) (ω : Fin 10000 → Bool) := ω i
def law : Measure (Fin 10000 → Bool) := Measure.pi (fun _ => fairBit)
instance : IsProbabilityMeasure law := by unfold law; infer_instance

theorem draw_law :
    (∀ x, iIndepFun (draws x) law) ∧ (∀ x i, law.map (draws x i) = model x) := by
  have hi (x) : iIndepFun (draws x) law :=
    iIndepFun_pi (μ := fun _ : Fin 10000 => fairBit) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have hl (x i) : law.map (draws x i) = model x := by
    rw [model,Kernel.const_apply]
    exact (measurePreserving_eval (fun _ : Fin 10000 => fairBit) i).map_eq
  exact ⟨hi,hl⟩

theorem lower_empirical :
    ∃ E : Set (Fin 10000 → Bool), MeasurableSet E ∧ 5/8 ≤ law.real E ∧
      ∀ ω ∈ E, ∀ x,
        let H := sampledKernel draws ω
        1/12 < rowVariance H (topV H reward 0) x ∧
        1/12 < rowVariance H (stateValue H Tests.SpreadCanary.rule reward 0) x := by
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  obtain ⟨hi,hl⟩ := draw_law
  obtain ⟨E,hm,hp,h⟩ := variation_results law model draws reward 0 (3/8)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) hi hl
    hr le_rfl zero_lt_one (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨E,hm,by linarith,?_⟩
  intro ω hw x H
  obtain ⟨f,hf⟩ := optimal_rule model hr le_rfl zero_lt_one
  have hu : f = fun _ => () := Subsingleton.elim _ _
  rw [hu] at hf
  have hv : rowVariance model (topV model reward 0) x = 1/4 := by
    rw [← hf]
    exact (Tests.SpreadCanary.exact_weight le_rfl zero_lt_one).1 x
  have a := (h ω hw).1 _ hf x
  have b := (h ω hw).2 x
  have he : (6 * (Fintype.card Bool:ℝ) * Fintype.card Unit / (3/8)) = 2^5 := by norm_num
  rw [hv,he,Real.log_pow] at a b
  have hb : Real.sqrt (2*9 * (↑(5:ℕ) * Real.log 2) / (↑(10000:ℕ) : ℝ)) < 2/25 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 2/25)).mpr
    norm_num
    linarith only [Real.log_two_lt_d9]
  norm_num at hb a b
  unfold H Tests.SpreadCanary.rule
  constructor
  · linarith only [b,hb,Real.log_two_lt_d9]
  · linarith only [a,hb,Real.log_two_lt_d9]

end Tests.VariationSampling
