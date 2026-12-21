import BanditRLProof.RL.HistoryCoverage
import BanditRLProof.RL.DiscountedOptimality
/-!
Agarwal et al., June 27, 2026, Assumption 4.1 (printed p. 54).
An original finite test case. Each positive level can be left only once.
A threshold on levels bounds the occupancy for arbitrary history policies.
The optimal policy leaves immediately, while stationary waiting earns zero.
-/

open MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL.HistoryCoverage
open scoped ENNReal
noncomputable section
namespace BanditRLProof.DiscountedRL.Countdown

section
abbrev Level := Fin 1002
abbrev Pair := Level × Bool

/-- Start at level 1001. -/
def initial : Level := ⟨1001,by decide⟩

/-- Only the false action at the start defers departure. -/
def waitAt (x : Pair) : Prop := x = (initial,false)

instance (x : Pair) : Decidable (waitAt x) := by
  unfold waitAt
  infer_instance

/-- Move one level down unless waiting. Level zero is absorbing. -/
def down (x : Pair) : Level :=
  if waitAt x then initial else ⟨x.1.val - 1,by omega⟩

/-- Deterministic transition for the countdown. -/
def step : Kernel Pair Level :=
  Kernel.deterministic down (measurable_of_countable _)

instance step_markov : IsMarkovKernel step := by
  unfold step
  infer_instance

/-- Waiting earns zero and all other pairs earn one. -/
def gain (x : Pair) : ℝ := if waitAt x then 0 else 1

/-- A positive level paired with an action that leaves it. -/
def transient (x : Pair) : Prop := x.1 ≠ 0 ∧ ¬ waitAt x

/-- Give each pair one unit of weight and each repeatable pair 99 extra units. -/
def logging : Measure Pair :=
  (2301 : ENNReal)⁻¹ • (Measure.count + (99 : ENNReal) • Measure.dirac (initial,false) +
    (99 : ENNReal) • Measure.dirac (0,false) + (99 : ENNReal) • Measure.dirac (0,true))

end

section
open scoped ENNReal
theorem mass :
  IsProbabilityMeasure logging ∧ ∀ x : Pair,
    (transient x → logging.real {x} = 1/2301) ∧
    (¬ transient x → logging.real {x} = 100/2301) := by
  have h : initial ≠ 0 := by decide
  constructor
  · constructor
    simp only [logging, Measure.smul_apply, Measure.add_apply, measure_univ, smul_eq_mul, mul_one,
      Measure.count_univ, Pair, Level]
    norm_num [ENNReal.inv_mul_cancel]
  · rintro ⟨s,a⟩
    by_cases hs : s = 0
    · subst s
      cases a <;> norm_num [transient,logging,measureReal_def,Measure.smul_apply,
        Measure.add_apply,Measure.dirac_apply,Set.indicator, h,Ne.symm h] <;>
        rw [ENNReal.toReal_add (by finiteness) (by finiteness)] <;> norm_num
    by_cases hx : (s,a) = (initial,false)
    · cases hx
      norm_num [transient, waitAt,logging,measureReal_def,Measure.smul_apply,
        Measure.add_apply,Measure.dirac_apply,Set.indicator,h,Ne.symm h]
      rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
      norm_num
    have hx' := Ne.symm hx
    norm_num [transient,waitAt,logging,measureReal_def,Measure.smul_apply,
      Measure.add_apply,Measure.dirac_apply,Set.indicator,hs,Ne.symm hs,hx,hx',ENNReal.toReal_add]
end

section
theorem event_return {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (s : S) (π : Policy S A)
    {γ : ℝ} (hγ : 0 < γ) (hlt : γ < 1) (D : Set (S × A)) :
    (visits P (Measure.dirac s) γ π).real D =
      (1-γ) * historyV P π (D.indicator (fun _ => (1:ℝ))) γ s := by
  have hd : MeasurableSet D := D.to_countable.measurableSet
  have h : start (Measure.dirac s) π = draw π [] s := Measure.dirac_bind (draw π []).measurable s
  rw [(visits_formula P (Measure.dirac s) γ hγ hlt π).2,historyV,
    ← (expected_hasSum (evolve P π) (draw π [] s) (r := fun z => D.indicator (fun _ => (1:ℝ)) z.now) (measurable_of_countable _)
      (fun z => eventPay_bounds D z.now) hγ.le hlt).tsum_eq]
  congr 1
  refine tsum_congr fun n => ?_
  rw [atDate,h,← integral_indicator_one hd,integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  rfl

theorem next_level (π : Policy Level Bool) (v : Level → ℝ) (z : Record Level Bool) :
    (∫ y, v y.now.1 ∂evolve step π z) = v (down z.now) := by
  change (∫ y, v y.now.1 ∂(draw π (z.now :: z.past) ∘ₖ step) z.now) = _
  rw [Kernel.comp_apply,step,Kernel.deterministic_apply,Measure.dirac_bind (draw π _).measurable]
  unfold draw
  simp only [Kernel.coe_mk]
  rw [integral_map (measurable_of_countable _).aemeasurable
    (measurable_of_countable _).aestronglyMeasurable]
  change (∫ _ : Bool, v (down z.now) ∂(π (z.now :: z.past) (down z.now) : Measure Bool)) = _
  rw [integral_const,probReal_univ,one_smul]
end

section
theorem level_inequality (x : Pair) (hx : transient x) (y : Pair) :
    ({x} : Set Pair).indicator (fun _ => (1:ℝ)) y +
      99/100 * (if x.1 ≤ down y then (1:ℝ) else 0) ≤
      if x.1 ≤ y.1 then (1:ℝ) else 0 := by
  have hd : down y ≤ y.1 := by
    unfold down
    split
    · rename_i h
      rw [show y = (initial,false) from h]
    · exact Nat.sub_le _ _
  by_cases he : y = x
  · subst y
    have hl : down x < x.1 := by
      have hn : x.1.val ≠ 0 := fun h => hx.1 (Fin.ext h)
      rw [down,if_neg hx.2]
      change x.1.val - 1 < x.1.val
      omega
    simp [not_le.mpr hl]
  rw [Set.indicator_of_notMem (show y ∉ ({x} : Set Pair) from he)]
  by_cases h : x.1 ≤ down y
  · norm_num [h,h.trans hd]
  · simp [h]
    split <;> norm_num

theorem single_visit (π : Policy Level Bool) (x : Pair) (hx : transient x) :
    (visits step (Measure.dirac initial) (99/100) π).real {x} ≤ 1/100 := by
  let v : Level → ℝ := fun s => if x.1 ≤ s then 1 else 0
  let r := ({x} : Set Pair).indicator (fun _ => (1:ℝ))
  have hr : ∀ y, r y ∈ Set.Icc (0:ℝ) 1 := eventPay_bounds {x}
  have hv (z : Record Level Bool) : |v z.now.1| ≤ 1 := by
    unfold v
    split <;> norm_num
  have hγ : (0:ℝ) < 99/100 := by norm_num
  have hlt : (99:ℝ)/100 < 1 := by norm_num
  let K := evolve step π
  have hu : ∀ z, fromPoint K (fun y => r y.now) (99/100) z ≤ v z.now.1 := by
    apply point_le_potential K (fun z => hr z.now) hγ.le hlt hv
    intro z
    rw [show K = _ from (rfl : K = evolve step π),next_level π v]
    exact level_inequality x hx z.now
  have hb : historyV step π r (99/100) initial ≤ 1 := by
    rw [historyV_average π hr hγ.le hlt]
    have hi : Integrable (fromPoint K (fun y => r y.now) (99/100)) (draw π [] initial) := by
      apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
      filter_upwards with z
      rw [Real.norm_of_nonneg (point_bounds K (fun y => hr y.now) hγ.le hlt z).1]
      exact (hu z).trans (abs_le.mp (hv z)).2
    simpa using integral_mono hi (integrable_const (1:ℝ))
      (fun z => (hu z).trans (abs_le.mp (hv z)).2)
  rw [event_return step initial π hγ hlt]
  exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hlt.le)).trans (by norm_num)

theorem coverage :
  (∀ (π : Policy Level Bool) (x : Pair), transient x →
    (visits step (Measure.dirac initial) (99/100) π).real {x} ≤ 1/100) ∧
  covers step (Measure.dirac initial) (99/100) logging (2301/100) := by
  refine ⟨single_visit,by norm_num,?_⟩
  intro π x
  by_cases hx : transient x
  · rw [(mass.2 x).1 hx]
    exact (single_visit π x hx).trans (by norm_num)
  · rw [(mass.2 x).2 hx]
    haveI := visits_probability step (Measure.dirac initial)
      (show (0:ℝ) < 99/100 by norm_num) (by norm_num) π
    exact measureReal_le_one.trans (by norm_num)
end

section
theorem gain_range (x : Pair) : gain x ∈ Set.Icc (0:ℝ) 1 := by
  unfold gain
  split <;> norm_num

theorem optimum :
    Candidate step gain (99/100) (fun _ => 100) (fun x => gain x + 99) (fun _ => true) := by
  refine ⟨⟨100,fun _ => by norm_num⟩,⟨100,?_⟩,?_,?_,?_⟩
  · intro x
    rw [abs_of_nonneg (by linarith [(gain_range x).1])]
    linarith [(gain_range x).2]
  · intro x
    rw [integral_const,probReal_univ,one_smul]
    ring
  · intro s
    norm_num [gain,waitAt]
  · intro s a
    linarith [(gain_range (s,a)).2]

theorem down_wait (f : Level → Bool) (hf : f initial = false) (x : Pair) :
    gain (down x, f (down x)) = gain x := by
  by_cases h : waitAt x
  · simp [down,h,hf,gain]
    simp [waitAt]
  have hn : down x ≠ initial := by
    rw [down,if_neg h]
    intro he
    have hval := congrArg Fin.val he
    change x.1.val - 1 = 1001 at hval
    have hlt : x.1.val < 1002 := x.1.isLt
    omega
  have hne : ¬ waitAt (down x,f (down x)) := fun he => hn (congrArg Prod.fst he)
  simp [gain,h,hne]

theorem waiting_value (f : Level → Bool) (hf : f initial = false) :
    historyV step (fixedRule f) gain (99/100) initial = 0 := by
  have hγ : (0:ℝ) ≤ 99/100 := by norm_num
  have hlt : (99:ℝ)/100 < 1 := by norm_num
  let K := evolve step (fixedRule f)
  let v : Record Level Bool → ℝ := fun z => gain z.now * 100
  have hb (z : Record Level Bool) : |v z| ≤ 100 := by
    unfold v gain
    split <;> norm_num
  have he (z : Record Level Bool) :
      gain z.now + 99/100 * (∫ y, v y ∂K z) = v z := by
    change gain z.now + 99/100 * (∫ y, v y ∂(draw (fixedRule f) (z.now :: z.past) ∘ₖ step) z.now) = _
    rw [Kernel.comp_apply,step,Kernel.deterministic_apply,Measure.dirac_bind (draw _ _).measurable]
    change gain z.now + 99/100 * (∫ y, v y ∂(Measure.dirac (f (down z.now))).map
      (fun a => (⟨z.now :: z.past,down z.now,a⟩ : Record Level Bool))) = _
    rw [Measure.map_dirac,integral_dirac]
    change gain z.now + 99/100 * (gain (down z.now,f (down z.now)) * 100) = gain z.now * 100
    rw [down_wait f hf]
    ring
  have eq := point_eq_potential K (fun z => gain_range z.now) hγ hlt hb he
  rw [historyV_average _ gain_range hγ hlt]
  change (∫ z, fromPoint K (fun y => gain y.now) (99/100) z
    ∂(Measure.dirac (f initial)).map (fun a => (⟨[],initial,a⟩ : Record Level Bool))) = _
  rw [Measure.map_dirac,integral_dirac,eq]
  simp [v,gain,waitAt,hf]

theorem loss :
  (∀ x, gain x ∈ Set.Icc (0:ℝ) 1) ∧
  topV step gain (99/100) initial = 100 ∧
  ∀ f : Level → Bool, f initial = false →
    historyV step (fixedRule f) gain (99/100) initial = 0 := by
  exact ⟨gain_range,congrFun (optimum.identify gain_range (by norm_num) (by norm_num)).2.1 initial,
    waiting_value⟩
end

end BanditRLProof.DiscountedRL.Countdown
