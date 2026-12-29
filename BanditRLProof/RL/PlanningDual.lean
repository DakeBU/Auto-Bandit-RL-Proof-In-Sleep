import BanditRLProof.RL.PlanningFlow

/-!
Agarwal et al., June 27, 2026, p. 17, the dual LP. Attainment holds
for every initial distribution. Full support gives optimality from
each state for any policy recovered from the optimal table.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)

def score (d : S × A → ℝ) : ℝ := (∑ x, d x * r x) / (1-γ)

def bestTable (μ : Measure S) (d : S × A → ℝ) : Prop :=
  inPoly P γ μ d ∧ ∀ e, inPoly P γ μ e → score r γ e ≤ score r γ d

def normalized (d : S × A → ℝ) (π : Kernel S A) : Prop :=
  ∀ s a, 0 < visits d s → (π s).real {a} = d (s,a) / visits d s

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

omit [MeasurableSingletonClass A] in
/-- The primal vector need not be feasible for this equality. -/
theorem gap_identity (hlt : γ < 1) {μ : Measure S} {d : S × A → ℝ}
    (hd : inPoly P γ μ d) (v : S → ℝ) :
    primalCost μ v - score r γ d =
      (∑ x, d x * (v x.1 - (r x + γ * ∫ t, v t ∂P x))) / (1-γ) := by
  rw [score,eq_div_iff (sub_pos.mpr hlt).ne',sub_mul,div_mul_cancel₀ _ (sub_pos.mpr hlt).ne']
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [flow_weight P hd v, Finset.mul_sum]
  have he : (∑ x, d x * (γ * ∫ t, v t ∂P x)) = ∑ x, γ * (d x * (∫ t, v t ∂P x)) :=
    sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he]
  ring

variable [Nonempty A]

theorem dual_bound (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    {μ : Measure S} {d : S × A → ℝ} (hd : inPoly P γ μ d) :
    score r γ d ≤ primalCost μ (topV P r γ) := by
  rw [← sub_nonneg, gap_identity P hlt hd]
  have hv : primalFeasible P r γ (topV P r γ) := (primal_least P hr hγ hlt).1
  exact div_nonneg (sum_nonneg fun x _ =>
    mul_nonneg (hd.1 x) (sub_nonneg.mpr (hv x.1 x.2))) (sub_pos.mpr hlt).le

/-- A deterministic optimal policy witnesses attainment of the dual objective. -/
theorem dual_optimum (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (μ : Measure S) [IsProbabilityMeasure μ] :
    IsGreatest {z | ∃ d, inPoly P γ μ d ∧ z = score r γ d}
      (primalCost μ (topV P r γ)) := by
  constructor
  · obtain ⟨f,hf⟩ := greedy_exists (topQ P r γ)
    let κ := Kernel.deterministic f (measurable_of_countable f)
    have h : stateValue P κ r γ = topV P r γ :=
      funext ((bounded_criterion P r γ hr hγ hlt ‹Nonempty A›).2.2 f hf).1
    have he := average_flow P κ hγ hlt μ
    exact ⟨_,he.1,by rw [← h]; exact he.2.2 r hr⟩
  · rintro _ ⟨d,hd,rfl⟩
    exact dual_bound P hr hγ hlt hd

theorem best_eq (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    {μ : Measure S} [IsProbabilityMeasure μ] {d : S × A → ℝ} (hd : bestTable P r γ μ d) :
    score r γ d = primalCost μ (topV P r γ) := by
  obtain ⟨e,he,heq⟩ := (dual_optimum P hr hγ hlt μ).1
  exact (dual_bound P hr hγ hlt hd.1).antisymm (heq.trans_le (hd.2 e he))

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

omit [MeasurableSingletonClass A] [MeasurableSingletonClass S] [IsMarkovKernel P] in
theorem positive_row (hγ : 0 ≤ γ) (hlt : γ < 1) {μ : Measure S} {d : S × A → ℝ}
    (hs : ∀ s, 0 < μ.real {s}) (hd : inPoly P γ μ d) (s : S) : 0 < visits d s := by
  rw [hd.2 s]
  exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) (hs s))
    (mul_nonneg hγ (sum_nonneg fun x _ => mul_nonneg measureReal_nonneg (hd.1 x)))

variable [Nonempty A]

theorem recover_random (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    {μ : Measure S} [IsProbabilityMeasure μ] {d : S × A → ℝ}
    (hs : ∀ s, 0 < μ.real {s}) (hd : bestTable P r γ μ d)
    (π : Kernel S A) [IsMarkovKernel π] (hp : normalized d π) :
    planMass P γ μ π = d ∧ stateValue P π r γ = topV P r γ := by
  have he := flow_identify P π hγ hlt hd.1 fun s a => by
    have h := positive_row P hγ hlt hs hd.1 s
    rw [hp s a h,mul_div_cancel₀ _ h.ne']
  have mono (s : S) : stateValue P π r γ s ≤ topV P r γ s := by
    have h := average_flow P π hγ hlt (Measure.dirac s)
    have hh := (h.2.2 r hr).trans_le (dual_bound P hr hγ hlt h.1)
    classical
    have he (t : S) : (Measure.dirac s).real {t} = if t = s then 1 else 0 := by
      by_cases h : t = s
      · simp [h,Measure.real]
      · simp [h,Ne.symm h,Measure.real]
    simpa [primalCost,he] using hh
  have eq : primalCost μ (stateValue P π r γ) = primalCost μ (topV P r γ) := by
    rw [(average_flow P π hγ hlt μ).2.2 r hr,he,← best_eq P hr hγ hlt hd]
    rfl
  refine ⟨he,funext fun s => (mono s).antisymm ?_⟩
  by_contra! h
  apply ne_of_lt _ eq
  exact (Finset.sum_lt_sum (fun t _ => mul_le_mul_of_nonneg_left (mono t)
    (hs t).le) ⟨s,mem_univ s,mul_lt_mul_of_pos_left h (hs s)⟩)

theorem recover_max (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    {μ : Measure S} [IsProbabilityMeasure μ] {d : S × A → ℝ}
    (hs : ∀ s, 0 < μ.real {s}) (hd : bestTable P r γ μ d)
    (f : S → A) (hf : greedyFor d f) : greedyFor (topQ P r γ) f := by
  have he := gap_identity (r := r) P hlt hd.1 (topV P r γ)
  rw [best_eq P hr hγ hlt hd,sub_self] at he
  have hz := (div_eq_zero_iff.mp he.symm).resolve_right (sub_pos.mpr hlt).ne'
  obtain ⟨v,q,g,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hq,hv,_⟩ := c.identify hr hγ hlt
  rw [hv] at hz
  simp_rw [c.update] at hz
  have hzero := (sum_eq_zero_iff_of_nonneg (fun x _ =>
    mul_nonneg (hd.1.1 x) (sub_nonneg.mpr (c.upper x.1 x.2)))).mp hz
  rw [hq]
  intro s a
  have hpos : 0 < d (s,f s) := by
    by_contra! h
    exact (positive_row P hγ hlt hs hd.1 s).not_ge
      (sum_nonpos fun b _ => (hf s b).trans h)
  have h := sub_eq_zero.mp ((mul_eq_zero.mp (hzero (s,f s) (mem_univ _))).resolve_left hpos.ne')
  exact (c.upper s a).trans_eq h

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

theorem zero_off (hγ : 0 ≤ γ) (hlt : γ < 1) (μ : Measure S)
    (f : S → A) (s : S) (a : A) (ha : a ≠ f s) :
    let κ := Kernel.deterministic f (measurable_of_countable f)
    planMass P γ μ κ (s,a) = 0 := by
  classical
  intro κ
  let b := ({(s,a)} : Set (S × A)).indicator (1 : S × A → ℝ)
  have hc (t : S) : (∫ x, b x ∂choose κ t) = 0 := by
    rw [choose_apply, integral_map measurable_prodMk_left.aemeasurable
      (measurable_of_countable b).aestronglyMeasurable]
    have he : (t,f t) ≠ (s,a) := by
      rintro h
      obtain ⟨rfl,h'⟩ := Prod.mk.inj h
      exact ha h'.symm
    simp [κ,Kernel.deterministic_apply,b,he]
  let K := transition P κ
  have hi (x) : (∫ z, b z ∂K x) = 0 := by
    rw [show K = choose κ ∘ₖ P from rfl,
      Kernel.integral_comp (η := choose κ) (κ := P) (a := x) (table_integrable b (K x))]
    simp [hc]
  have h (y : S) : startMass P γ κ y (s,a) = 0 := by
    change (1-γ) * expected K (choose κ y) b γ = 0
    rw [← (expected_hasSum K (choose κ y) (measurable_of_countable b)
      (eventPay_bounds {(s,a)}) hγ hlt).tsum_eq]
    have e (n : ℕ) : (∫ x, b x ∂marginal K (choose κ y) n) = 0 := by
      cases n with
      | zero => rw [marginal_zero,hc]
      | succ n =>
        rw [marginal_succ,integral_after_kernel _ _ (table_integrable b _)]
        simp [hi]
    simp [e]
  simp [planMass,h]

theorem deterministic_rows (hγ : 0 ≤ γ) (hlt : γ < 1) (μ : Measure S) (f : S → A) :
    let κ := Kernel.deterministic f (measurable_of_countable f)
    normalized (planMass P γ μ κ) κ := by
  classical
  intro κ s a hs
  have hz (b : A) (hb : b ≠ f s) : planMass P γ μ κ (s,b) = 0 :=
    zero_off P hγ hlt μ f s b hb
  by_cases h : a = f s
  · have he : visits (planMass P γ μ κ) s = planMass P γ μ κ (s,f s) :=
      sum_eq_single_of_mem (f s) (mem_univ _) fun b _ hb => hz b hb
    rw [h,← he,div_self hs.ne']
    simp [κ,Kernel.deterministic_apply,Measure.real]
  · rw [hz _ h,zero_div]
    simp [κ,Kernel.deterministic_apply,Measure.real,Ne.symm h]

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] {r : S × A → ℝ} {γ : ℝ}

variable [Nonempty A]

theorem action_lift (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (π : Kernel S A) [IsMarkovKernel π] (he : stateValue P π r γ = topV P r γ) :
    actionValue P π r γ = topQ P r γ := by
  obtain ⟨v,q,g,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨hq,hv,_⟩ := c.identify hr hγ hlt
  funext x
  rw [(stationary_consistency P π hr hγ hlt).2,he,hv,hq,c.update]

/-- Full support permits recovery from every row, including all maximum ties. -/
theorem recover_optimal (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (μ : Measure S) [IsProbabilityMeasure μ] (hs : ∀ s, 0 < μ.real {s}) :
    ∀ d, bestTable P r γ μ d →
      (∀ s, 0 < visits d s) ∧
      (∃ π : Kernel S A, IsMarkovKernel π ∧ normalized d π) ∧
      (∀ (π : Kernel S A) [IsMarkovKernel π], normalized d π →
        planMass P γ μ π = d ∧ stateValue P π r γ = topV P r γ ∧ actionValue P π r γ = topQ P r γ) ∧
      (∃ f : S → A, greedyFor d f) ∧
      (∀ f : S → A, greedyFor d f →
        let κ := Kernel.deterministic f (measurable_of_countable f)
        stateValue P κ r γ = topV P r γ ∧ actionValue P κ r γ = topQ P r γ ∧
        ((∀ e, bestTable P r γ μ e → e = d) → normalized d κ)) := by
  intro d hd
  refine ⟨positive_row P hγ hlt hs hd.1,?_,?_,greedy_exists d,?_⟩
  · obtain ⟨π,hπ,hw⟩ := disintegrate_table d hd.1.1
    refine ⟨π,hπ,fun s a h => ?_⟩
    rw [eq_div_iff h.ne',hw s a,mul_comm]
  · intro π hπ hp
    obtain ⟨hw,hv⟩ := recover_random P hr hγ hlt hs hd π hp
    exact ⟨hw,hv,action_lift P hr hγ hlt π hv⟩
  · intro f hf κ
    have ht := recover_max P hr hγ hlt hs hd f hf
    have hb := (bounded_criterion P r γ hr hγ hlt ‹Nonempty A›).2.2 f ht
    have hv : stateValue P κ r γ = topV P r γ := funext hb.1
    refine ⟨hv,funext hb.2,?_⟩
    intro hu
    have he := average_flow P κ hγ hlt μ
    have hscore : primalCost μ (topV P r γ) = score r γ (planMass P γ μ κ) := by
      rw [← hv]
      exact he.2.2 _ hr
    have hd' : bestTable P r γ μ (planMass P γ μ κ) :=
      ⟨he.1,fun e h => (dual_bound P hr hγ hlt h).trans_eq hscore⟩
    rw [← hu _ hd']
    exact deterministic_rows P hγ hlt μ f

end

end BanditRLProof.DiscountedRL
