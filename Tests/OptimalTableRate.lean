import BanditRLProof.RL.OptimalTableRate
import Tests.GenerativeSampling
import Tests.VarianceComparison

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary
noncomputable section
namespace Tests.RLRateCanary

def observations (_ : Bool × Unit) (i : Fin 1000000) (ω : Fin 1000000 → Bool) := ω i
def experiment : Measure (Fin 1000000 → Bool) := Measure.pi (fun _ => fairBit)
instance : IsProbabilityMeasure experiment := by unfold experiment; infer_instance

private theorem applies {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) :
    ∃ E : Set (Fin 1000000 → Bool), MeasurableSet E ∧ 23/32 ≤ experiment.real E ∧
      ∀ ω ∈ E,
        let z := Real.log (2^12) / 1000000
        ‖topQ model reward γ - topQ (sampledKernel observations ω) reward γ‖ ≤
          γ * Real.sqrt (576 / (1-γ)^3 * z) + 576 * γ / (1-γ)^3 * z := by
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  have hi (x) : iIndepFun (observations x) experiment :=
    iIndepFun_pi (μ := fun _ : Fin 1000000 => fairBit) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have hl (x i) : experiment.map (observations x i) = model x := by
    rw [model,Kernel.const_apply]
    exact (measurePreserving_eval (fun _ : Fin 1000000 => fairBit) i).map_eq
  obtain ⟨E,hm,hp,h⟩ := rate_results experiment model observations reward γ (9/32)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) hi hl
    hr hγ hlt (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨E,hm,by linarith,?_⟩
  intro ω hw
  have a := h ω hw
  norm_num at a ⊢
  exact a

theorem zero_discount :
    ∃ E : Set (Fin 1000000 → Bool), MeasurableSet E ∧ 23/32 ≤ experiment.real E ∧
      ∀ ω ∈ E, topQ model reward 0 = topQ (sampledKernel observations ω) reward 0 := by
  obtain ⟨E,hm,hp,h⟩ := applies le_rfl zero_lt_one
  refine ⟨E,hm,hp,?_⟩
  intro ω hw
  have he := h ω hw
  simpa [sub_eq_zero] using he

theorem million :
    ∃ E : Set (Fin 1000000 → Bool), MeasurableSet E ∧ 23/32 ≤ experiment.real E ∧
      ∀ ω ∈ E, ‖topQ model reward (1/2) -
        topQ (sampledKernel observations ω) reward (1/2)‖ < 1/8 := by
  obtain ⟨E,hm,hp,h⟩ := applies (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  refine ⟨E,hm,hp,?_⟩
  intro ω hw
  apply lt_of_le_of_lt (h ω hw)
  dsimp only
  rw [Real.log_pow]
  have hb : Real.sqrt (576 / (1-1/2)^3 * (↑(12:ℕ) * Real.log 2 / 1000000)) < 1/5 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/5)).mpr
    norm_num
    linarith only [Real.log_two_lt_d9]
  norm_num at hb ⊢
  linarith only [hb,Real.log_two_lt_d9]

end Tests.RLRateCanary
end

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary Tests.RLRateCanary
noncomputable section
namespace Tests.RLValueCanary

def risk : ℝ := 4608 / Real.exp (1000000 / 73728)

theorem exact_threshold :
    0 < risk ∧ risk < 1 ∧
    2304 * (Fintype.card Bool : ℝ) * Fintype.card Unit / (1-1/2)^3 *
      (Real.log (2304 * Fintype.card Bool * Fintype.card Unit / risk) / (1/2)^2) =
      (Fintype.card Bool:ℝ) * Fintype.card Unit * (↑(1000000:ℕ) : ℝ) := by
  have hp : 4608 < Real.exp (1000000 / 73728) := by
    apply lt_trans (b := Real.exp (↑(13:ℕ) * 1)) _ (Real.exp_lt_exp.mpr (by norm_num))
    rw [Real.exp_nat_mul]
    have h : (2:ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    exact lt_trans (by norm_num : (4608:ℝ) < 2^13) (pow_lt_pow_left₀ h (by norm_num) (by decide))
  refine ⟨by unfold risk; positivity,(div_lt_one (by positivity)).mpr hp,?_⟩
  have h : 2304 * (Fintype.card Bool:ℝ) * Fintype.card Unit / risk =
      Real.exp (1000000 / 73728) := by
    unfold risk
    norm_num
  rw [h,Real.log_exp]
  norm_num

theorem exact_sample :
    ∃ E : Set (Fin 1000000 → Bool), MeasurableSet E ∧ 1 - risk ≤ experiment.real E ∧
      ∀ ω ∈ E, ‖topQ (sampledKernel observations ω) reward (1/2) -
        topQ model reward (1/2)‖ ≤ 1/2 := by
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  have hi (x) : iIndepFun (observations x) experiment :=
    iIndepFun_pi (μ := fun _ : Fin 1000000 => fairBit) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have hl (x i) : experiment.map (observations x i) = model x := by
    rw [model,Kernel.const_apply]
    exact (measurePreserving_eval (fun _ : Fin 1000000 => fairBit) i).map_eq
  obtain ⟨hd,hd',he⟩ := exact_threshold
  exact value_sample_results experiment model observations reward (1/2) risk (1/2)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) hi hl
    hr (by norm_num) (by norm_num) hd hd' (by norm_num) (by norm_num) he.le

end Tests.RLValueCanary
end

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.VariationCanary
noncomputable section
namespace Tests.DirectionGap

def batch (x : Bool × Bool) (i : Fin 2) (_ : Unit) : Bool :=
  x.2 || decide (i = 1)
abbrev table := sampledKernel batch ()

private theorem valid (x) : pay x ∈ Set.Icc 0 1 := by unfold pay; split <;> simp
private theorem disc : (0:ℝ) ≤ 1/2 := by norm_num
private theorem lt : (1:ℝ)/2 < 1 := by norm_num

private theorem true_avg (x) (v : Bool → ℝ) :
    (∫ s, v s ∂env false x) = (v false + v true) / 2 := by
  change (∫ s, v s ∂empiricalRow (fun i => bits false x i ())) = _
  rw [row_average,Fin.sum_univ_two]
  norm_num [bits]

private theorem sample_avg (x) (v : Bool → ℝ) :
    (∫ s, v s ∂table x) = (v x.2 + v true) / 2 := by
  change (∫ s, v s ∂empiricalRow (fun i => batch x i ())) = _
  rw [row_average,Fin.sum_univ_two]
  norm_num [batch]

private def sampleQ (x : Bool × Bool) : ℝ := pay x + if x.2 then 1 else 3/4

private theorem optimal :
    topQ (env false) pay (1/2) = (fun x => pay x + 1/2) ∧
    topQ table pay (1/2) = sampleQ ∧
    stateValue table (Kernel.deterministic (fun _ => true) measurable_const) pay (1/2) =
      topV table pay (1/2) := by
  constructor
  · have hf := (tied false).2
    rw [← optimal_pair (env false) valid disc lt (fun _ => false) hf]
    funext x
    unfold evalQ
    rw [(stationary_consistency (env false) _ valid disc lt).2 x,hf,(tied false).1,true_avg]
    norm_num [val]
  have c : Candidate table pay (1/2) (val true) sampleQ (fun _ => true) := by
    refine ⟨⟨2,?_⟩,⟨2,?_⟩,?_,?_,?_⟩
    · intro s; cases s <;> norm_num [val]
    · rintro ⟨s,a⟩
      cases s <;> cases a <;> norm_num [sampleQ,pay]
    · rintro ⟨s,a⟩
      rw [sample_avg]
      cases a <;> norm_num [sampleQ,val]
    · intro s; cases s <;> norm_num [sampleQ,pay,val]
    · intro s a; cases s <;> cases a <;> norm_num [sampleQ,pay,val]
  obtain ⟨hq,hv,_⟩ := c.identify valid disc lt
  refine ⟨hq,?_⟩
  funext s
  rw [hv]
  exact (deterministic_consistency table (fun _ => true) valid disc lt s).trans
    ((c.stationary_action valid disc lt _).trans (c.best s))

private def entry (b a : Bool) : ℝ := (if a then -1/4 else 0) + if b then -1/4 else 0

private theorem row_width (b : Bool) (w : Bool × Bool → ℝ)
    (h : ∀ s a, w (s,a) = entry b a) :
    ‖w‖ = if b then 1/2 else 1/4 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by split <;> norm_num :
      0 ≤ if b then (1:ℝ)/2 else 1/4)).mpr
    rintro ⟨s,a⟩
    rw [h]
    cases a <;> cases b <;> norm_num [entry]
  · have e := norm_le_pi_norm w (false,true)
    rw [h] at e
    cases b <;> norm_num [entry] at e ⊢ <;> exact e

private theorem shifted (b : Bool) (s a : Bool) :
    propagatedShift (env false) table (1/2) (topV (env false) pay (1/2)) (fun _ => b)
      (s,a) = entry b a := by
  let w := propagatedShift (env false) table (1/2) (topV (env false) pay (1/2)) (fun _ => b)
  have e (i j : Bool) : w (i,j) = (if j then -1/4 else 0) +
      1/2 * ((w (j,b) + w (true,b)) / 2) := by
    unfold w
    rw [shift_step (env false) table disc lt _ _ (i,j),rowShift,true_avg,sample_avg,sample_avg]
    rw [(tied false).1]
    cases j <;> norm_num [val]
  change w (s,a) = _
  have h := e true b
  have k := e false b
  have t := e s a
  unfold entry
  cases b <;> cases a <;> norm_num at h k t ⊢ <;> linarith only [h,k,t]

theorem one_side :
  let P := env false
  let H := table
  let f := fun _ : Bool => false
  let g := fun _ : Bool => true
  let diff := topQ P pay (1/2) - topQ H pay (1/2)
  let w := propagatedShift P H (1/2) (topV P pay (1/2))
  stateValue P (Kernel.deterministic f measurable_const) pay (1/2) = topV P pay (1/2) ∧
  stateValue H (Kernel.deterministic g measurable_const) pay (1/2) = topV H pay (1/2) ∧
  w g ≤ diff ∧ diff ≤ w f ∧
  ‖w f‖ = 1/4 ∧ ‖diff‖ = 1/2 ∧ ‖w g‖ = 1/2 := by
  intro P H f g diff w
  obtain ⟨hp,hh,hg⟩ := optimal
  have hf := (tied false).2
  obtain ⟨hu,hl⟩ := component_bounds P H pay (1/2) inferInstance valid disc lt f g hf hg
  refine ⟨hf,hg,hl,hu,row_width false _ (shifted false),?_,row_width true _ (shifted true)⟩
  apply row_width true diff
  intro s a
  unfold diff P H
  rw [Pi.sub_apply,hp,hh]
  cases a <;> norm_num [entry,sampleQ]

end Tests.DirectionGap
