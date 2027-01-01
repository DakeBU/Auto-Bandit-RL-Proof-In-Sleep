import BanditRLProof.RL.PlanningTransfer

/-!
Agarwal et al., June 27, 2026, p. 27. The fitted direction for Theorem 2.6.
The active-row argument draws on Zurek and Chen, arXiv:2611.19566, Section 7.
Here a finite replacement family yields three representatives for a row.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {I : Type*} [Fintype I] [Nonempty I]
    (active : I → Prop) (key radius : I → ℝ) (e : I → I → ℝ)

private theorem first_bad (p : I → Prop) (v : I → ℝ) :
    ∃ i, ∀ j, p j → p i ∧ v i ≤ v j := by
  classical
  let s := univ.filter p
  by_cases h : s.Nonempty
  · obtain ⟨i,hi,hm⟩ := exists_min_image s v h
    exact ⟨i,fun j hj => ⟨(mem_filter.mp hi).2,hm j (mem_filter.mpr ⟨mem_univ _,hj⟩)⟩⟩
  · exact ⟨Classical.arbitrary I,fun j hj => False.elim
      (h ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩)⟩

/-- Three fixed columns detect every violation on the diagonal. -/
theorem cover_three :
  (∀ i j, active i → active j → key i ≤ key j →
    e i i ≤ e j i ∧ e i j ≤ e j j) →
  (∀ i j, ¬active i → ¬active j → radius i = radius j ∧ ∀ k, e k i = e k j) →
  ∃ a b c : I, ∀ j : I,
    |e j a| ≤ radius a → |e j b| ≤ radius b → |e j c| ≤ radius c →
    |e j j| ≤ radius j := by
  intro order same
  obtain ⟨a,ha⟩ := first_bad (fun i => active i ∧ radius i < e i i) key
  obtain ⟨b,hb⟩ := first_bad (fun i => active i ∧ e i i < -radius i) (fun i => -key i)
  obtain ⟨c,hc⟩ := first_bad (fun i => ¬ active i) key
  refine ⟨a,b,c,?_⟩
  intro j ua ub uc
  by_cases h : active j
  · rw [abs_le]
    constructor
    · by_contra! bad
      obtain ⟨⟨h₁,h₂⟩,hle⟩ := hb j ⟨h,bad⟩
      exact (not_lt.mpr ((abs_le.mp ub).1.trans
        (order j b h h₁ (neg_le_neg_iff.mp hle)).2)) h₂
    · by_contra! bad
      obtain ⟨⟨h₁,h₂⟩,hle⟩ := ha j ⟨h,bad⟩
      exact (not_lt.mpr ((order a j h₁ h hle).1.trans (abs_le.mp ua).2)) h₂
  · obtain ⟨hr,he⟩ := same j c h (hc j h).1
    rw [he j,hr]
    exact uc
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) {γ : ℝ}

/-- A changed row is active when discount is positive and its action attains the optimum. -/
def row_active (γ : ℝ) (x : S × A) : Prop :=
  0 < γ ∧ topV P r γ x.1 = r x + γ * ∫ s, topV P r γ s ∂P x

/-- A positive maximum difference must occur at the state whose row may change. -/
theorem boundary_max [Nonempty A] (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) (ho : ∀ y, y ≠ x → P y = H y)
    {d : ℝ} (hd : 0 ≤ d)
    (hx : row_active P r γ x → topV P r γ x.1 - topV H r γ x.1 ≤ d) (s : S) :
    topV P r γ s - topV H r γ s ≤ d := by
  classical
  obtain ⟨u,q,f,c⟩ := candidate_exists P hr hγ hlt
  obtain ⟨v,p,g,b⟩ := candidate_exists H hr hγ hlt
  have hu := (c.identify hr hγ hlt).2.1
  have hv := (b.identify hr hγ hlt).2.1
  rw [hu,hv]
  obtain ⟨t,_,hmax⟩ := exists_max_image (univ : Finset S)
    (fun i => u i-v i) ⟨s,mem_univ _⟩
  apply (hmax s (mem_univ _)).trans
  by_contra! h
  have pos : 0 < u t - v t := lt_of_le_of_lt hd h
  have a : u t = r (t,f t) + γ * ∫ y,u y ∂P (t,f t) := by rw [c.update,c.best]
  have e : r (t,f t) + γ * (∫ y,v y ∂H (t,f t)) ≤ v t := by
    rw [b.update]
    exact b.upper _ _
  rcases hγ.eq_or_lt with he|hp
  · rw [← he] at a e
    linarith only [a,e,pos]
  by_cases hy : (t,f t) = x
  · subst x
    have k := hx ⟨hp,by rw [hu]; exact a⟩
    rw [hu,hv] at k
    exact h.not_ge k
  rw [ho _ hy] at a
  have i := integral_mono (table_integrable (fun y => u y-v y) (H (t,f t)))
    (integrable_const (u t-v t)) (fun y => hmax y (mem_univ _))
  rw [integral_sub (table_integrable _ _) (table_integrable _ _),
    integral_const,probReal_univ,one_smul] at i
  linarith only [a,e,mul_le_mul_of_nonneg_left i hp.le,mul_pos (sub_pos.mpr hlt) pos]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) {γ : ℝ}

/-- Order the two row averages in both directions using the values at the affected state. -/
theorem active_order [Nonempty A] (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A) (ho : ∀ y, y ≠ x → P y = H y)
    (hp : row_active P r γ x) (hh : row_active H r γ x)
    (h : topV P r γ x.1 ≤ topV H r γ x.1) :
    (∫ s, topV P r γ s ∂P x) ≤
      (∫ s, topV P r γ s ∂H x) ∧
    (∫ s, topV H r γ s ∂P x) ≤
      (∫ s, topV H r γ s ∂H x) := by
  let u := topV P r γ
  let v := topV H r γ
  let d := v x.1 - u x.1
  have hd : 0 ≤ d := sub_nonneg.mpr h
  have b (s) : v s - u s ≤ d :=
    boundary_max H P r hr hγ hlt x (fun y hy => (ho y hy).symm) hd (fun _ => le_rfl) s
  have k (m : Measure S) [IsProbabilityMeasure m] :
      γ * ((∫ s,v s ∂m) - ∫ s,u s ∂m) ≤ d := by
    have i := integral_mono (table_integrable (fun s => v s-u s) m) (integrable_const d) b
    rw [integral_sub (table_integrable _ _) (table_integrable _ _),integral_const,
      probReal_univ,one_smul] at i
    exact (mul_le_mul_of_nonneg_left i hγ).trans (mul_le_of_le_one_left hd hlt.le)
  have a := k (P x)
  have c := k (H x)
  unfold d v u at a c
  constructor <;>
    apply (mul_le_mul_iff_right₀ hp.1).mp <;> linarith only [a,c,hp.2,hh.2]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    (r : S × A → ℝ) {γ : ℝ}

private theorem cover_indices {I : Type*} (e : I → I → ℝ) (r : I → ℝ)
    (a b c : I) (h : ∀ j, |e j a| ≤ r a → |e j b| ≤ r b → |e j c| ≤ r c → |e j j| ≤ r j) :
    ∃ pick : Fin 3 → I, ∀ j, (∀ t, |e j (pick t)| ≤ r (pick t)) → |e j j| ≤ r j := by
  refine ⟨![a,b,c],?_⟩
  intro j hj
  exact h j (hj 0) (hj 1) (hj 2)

set_option maxHeartbeats 500000 in
omit [IsMarkovKernel P] in
/-- Separate the two active tails and the shared inactive direction. -/
theorem row_cover [Nonempty A] (hr : ∀ y, r y ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (x : S × A)
    {I : Type*} [Fintype I] [Nonempty I]
    (K : I → Kernel (S × A) S) [∀ i, IsMarkovKernel (K i)]
    (ho : ∀ i j y, y ≠ x → K i y = K j y)
    (ρ : (S → ℝ) → ℝ) :
    ∃ pick : Fin 3 → I, ∀ j,
      (∀ b, |rowShift (K j) P (topV (K (pick b)) r γ) x| ≤ ρ (topV (K (pick b)) r γ)) →
      |rowShift (K j) P (topV (K j) r γ) x| ≤ ρ (topV (K j) r γ) := by
  let V := fun i => topV (K i) r γ
  let e := fun j i => rowShift (K j) P (V i) x
  let act := fun i => row_active (K i) r γ x
  have order (i j) (hi : act i) (hj : act j) (he : V i x.1 ≤ V j x.1) :
      e i i ≤ e j i ∧ e i j ≤ e j j := by
    obtain ⟨p,q⟩ := active_order (K i) (K j) r hr hγ hlt x (ho i j) hi hj he
    unfold e rowShift
    exact ⟨sub_le_sub p (le_refl (∫ s,V i s ∂P x)),sub_le_sub q (le_refl (∫ s,V j s ∂P x))⟩
  have same (i j) (hi : ¬ act i) (hj : ¬ act j) :
      ρ (V i) = ρ (V j) ∧ ∀ k, e k i = e k j := by
    have eq : V i = V j := by
      funext s
      exact le_antisymm
        (sub_nonpos.mp (boundary_max (K i) (K j) r hr hγ hlt x (ho i j) le_rfl
          (fun k => (hi k).elim) s))
        (sub_nonpos.mp (boundary_max (K j) (K i) r hr hγ hlt x (ho j i) le_rfl
          (fun k => (hj k).elim) s))
    exact ⟨congrArg ρ eq,fun k => congrArg (fun u => rowShift (K k) P u x) eq⟩
  obtain ⟨a,b,c,hc⟩ := cover_three act (fun i => V i x.1) (fun i => ρ (V i)) e order same
  exact cover_indices e (fun i => ρ (V i)) a b c hc
end

section
variable {Ω T U : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace U]
    [Fintype T] [Fintype U] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- Sum a uniform conditional estimate over a finite independent partition. -/
theorem held_out (X : Ω → T) (Y : Ω → U) (hy : Measurable Y)
    (hi : IndepFun X Y μ) (bad : U → Set T) {b : ℝ}
    (hb : ∀ y, μ.real (X ⁻¹' bad y) ≤ b) :
    μ.real {ω | X ω ∈ bad (Y ω)} ≤ b := by
  classical
  let part (y : U) := Y ⁻¹' {y}
  have hp (y) : MeasurableSet (part y) := hy (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint part) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun ω (h : Y ω = i) (k : Y ω = j) => hij (h.symm.trans k)
  have hs : ∑ y, μ.real (part y) = 1 := by
    rw [← measureReal_iUnion_fintype hd hp,
      show (⋃ y,part y) = Set.univ from Set.eq_univ_of_forall fun ω =>
        Set.mem_iUnion.mpr ⟨Y ω,rfl⟩,probReal_univ]
  let f (y) := X ⁻¹' bad y ∩ part y
  have hsub : {ω | X ω ∈ bad (Y ω)} ⊆ ⋃ y,f y :=
    fun ω h => Set.mem_iUnion.mpr ⟨Y ω,h,rfl⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le f).trans ?_)
  calc
    _ ≤ ∑ y, b * μ.real (part y) := by
      apply sum_le_sum
      intro y _
      have he : μ.real (f y) = μ.real (X ⁻¹' bad y) * μ.real (part y) := by
        unfold f part
        simp only [measureReal_def,hi.measure_inter_preimage_eq_mul _ _
          (Set.to_countable (bad y)).measurableSet (measurableSet_singleton y),ENNReal.toReal_mul]
      rw [he]
      exact mul_le_mul_of_nonneg_right (hb y) measureReal_nonneg
    _ = b := by rw [← mul_sum,hs,mul_one]
end

section
variable {Ω T U : Type*} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace U]
    [Fintype T] [Fintype U] [MeasurableSingletonClass T] [MeasurableSingletonClass U]
    (μ : Measure Ω)

/-- Separate one block from the table with that block masked. -/
theorem isolate_row {I : Type*} [Fintype I] [DecidableEq I] (X : I → Ω → T)
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (i : I) (v : T) :
    let Y := fun ω => Function.update (fun j => X j ω) i v
    Measurable Y ∧ IndepFun (X i) Y μ := by
  intro Y
  let s : Finset I := {i}
  let t : Finset I := univ.erase i
  have hst : Disjoint s t := by simp [s,t]
  let f := fun (x : s → T) => x ⟨i,by simp [s]⟩
  let g := fun (x : t → T) (j : I) =>
    if h : j = i then v else x ⟨j,by simp [t,h]⟩
  have he : Y = g ∘ (fun ω (j : t) => X j ω) := by
    funext ω j
    by_cases h : j = i
    · subst j; simp [Y,g]
    · simp [Y,g,h]
  rw [he]
  have hg : Measurable g := measurable_of_countable _
  refine ⟨hg.comp (measurable_pi_lambda _ (fun j => hx j)),?_⟩
  exact (iIndepFun.indepFun_finset s t hst hi hx).comp
    (show Measurable f from measurable_of_countable _) hg
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]

/-- Evaluate a finite table of successor samples as a frequency kernel. -/
abbrev batchKernel (y : S × A → Fin N → S) :=
  sampledKernel (fun x i (_ : Unit) => y x i) ()

/-- Choose three bounded values without knowing the withheld sample block. -/
theorem representatives [Nonempty S] [Nonempty A] [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) (r : S × A → ℝ) {γ : ℝ}
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : S × A) (y : S × A → Fin N → S) (ρ : (S → ℝ) → ℝ) :
    ∃ V : Fin 3 → S → ℝ, (∀ b s,V b s ∈ Set.Icc 0 (1-γ)⁻¹) ∧
      ∀ j : Fin N → S,
        let H := batchKernel (Function.update y x j)
        (∀ b, |(∫ s,V b s ∂empiricalRow j) - ∫ s,V b s ∂P x| ≤ ρ (V b)) →
        |rowShift H P (topV H r γ) x| ≤ ρ (topV H r γ) := by
  let K := fun j => batchKernel (Function.update y x j)
  have hk (j) (a) : K j a = empiricalRow (Function.update y x j a) := rfl
  have ho (i j) (a : S × A) (ha : a ≠ x) : K i a = K j a := by
    rw [hk,hk,Function.update_of_ne ha,Function.update_of_ne ha]
  obtain ⟨pick,hp⟩ := row_cover P r hr hγ hlt x K ho ρ
  refine ⟨fun b => topV (K (pick b)) r γ,?_,?_⟩
  · intro b s
    obtain ⟨f,hf⟩ := optimal_rule (K (pick b)) hr hγ hlt
    dsimp only
    rw [← hf,deterministic_consistency _ f hr hγ hlt s]
    exact actionValue_bounds _ _ hr hγ hlt _
  · intro j H h
    refine hp j (fun b => ?_)
    rw [rowShift,hk,Function.update_self]
    exact h b
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

theorem single_test
    (hx : ∀ x i, Measurable (X x i)) (hi : ∀ x, iIndepFun (X x) μ)
    (hl : ∀ x i, μ.map (X x i) = P x) (x : S × A)
    (v : S → ℝ) {B L : ℝ} (hb : 0 < B) (hL : 0 < L)
    (hv : ∀ s,v s ∈ Set.Icc 0 B) :
    let z := L/N
    μ.real {ω | Real.sqrt (32*rowVariance P v x*z) + 16*B*z <
      |(∫ s,v s ∂empiricalRow (fun i => X x i ω)) - ∫ s,v s ∂P x|} ≤
      2 * Fintype.card S * (Fintype.card A:ℝ) * Real.exp (-(2*L)) := by
  intro z
  obtain ⟨E,me,pe,h⟩ := bernstein_rows μ P X hx hi hl v hb (by positivity : 0 < 2*L) hv
  refine le_trans (measureReal_mono (s₂ := Eᶜ) ?_) ?_
  · intro ω hw hω
    have a := h ω hω x
    rw [rowShift,abs_sub_comm] at a
    have hz : 0 ≤ z := by unfold z; positivity
    have hr : 0 ≤ rowVariance P v x := sub_nonneg.mpr (average_square _ _)
    refine (not_lt.mpr (a.trans ?_)) hw
    apply add_le_add
    · rw [← Real.sqrt_mul (by positivity)]
      apply Real.sqrt_le_sqrt
      rw [show 2*(2*L)/N = 4*z by unfold z; ring]
      linarith only [mul_nonneg hr hz]
    · rw [show 2*(2*L)/(3*N) = 4*z/3 by unfold z; ring]
      linarith only [mul_nonneg hb.le hz]
  · linarith only [pe,probReal_add_probReal_compl (μ := μ) me]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Bound the failure probability for the optimal direction fitted to the tested row. -/
theorem fitted_row [Nonempty S] [Nonempty A]
    (hx : ∀ x i, Measurable (X x i)) (hi : ∀ x, iIndepFun (X x) μ)
    (hj : iIndepFun (fun x ω i => X x i ω) μ) (hl : ∀ x i, μ.map (X x i) = P x)
    (hr : ∀ x,r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    {L : ℝ} (hL : 0 < L) (x : S × A) :
    let z := L/N
    ∃ E : Set Ω, MeasurableSet E ∧ μ.real E ≤
      3 * (2 * Fintype.card S * (Fintype.card A:ℝ) * Real.exp (-(2*L))) ∧
      ∀ ω ∉ E,
        let H := sampledKernel X ω
        |rowShift H P (topV H r γ) x| ≤
          Real.sqrt (32 * rowVariance P (topV H r γ) x * z) + 16 * (1-γ)⁻¹ * z := by
  classical
  intro z
  let rows := fun y ω i => X y i ω
  let Y := fun ω => Function.update (fun y => rows y ω) x (fun _ => x.1)
  have hm (y) : Measurable (rows y) := measurable_pi_lambda _ (hx y)
  have hm' : Measurable Y ∧ IndepFun (rows x) Y μ :=
    isolate_row μ rows hm hj x (fun _ => x.1)
  let ρ := fun u => Real.sqrt (32*rowVariance P u x*z) + 16*(1-γ)⁻¹*z
  choose V hv hp using fun y : S × A → Fin N → S => representatives P r hr hγ hlt x y ρ
  let bad := fun b y => {j : Fin N → S | ρ (V y b) <
    |(∫ s,V y b s ∂empiricalRow j) - ∫ s,V y b s ∂P x|}
  let fail := fun b => {ω | rows x ω ∈ bad b (Y ω)}
  have hf (b : Fin 3) : MeasurableSet (fail b) := by
    let D := {p : (Fin N → S) × (S × A → Fin N → S) | p.1 ∈ bad b p.2}
    exact ((hm x).prodMk hm'.1) (Set.to_countable D).measurableSet
  have hq (b : Fin 3) : μ.real (fail b) ≤
      2 * Fintype.card S * (Fintype.card A:ℝ) * Real.exp (-(2*L)) :=
    held_out μ (rows x) Y hm'.1 hm'.2 (bad b) (fun y =>
      single_test μ P X hx hi hl x (V y b) (inv_pos.mpr (sub_pos.mpr hlt)) hL (hv y b))
  refine ⟨⋃ b,fail b,MeasurableSet.iUnion hf,?_,?_⟩
  · have h := (measureReal_iUnion_fintype_le (μ := μ) fail).trans
      (sum_le_sum (fun b _ => hq b))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using h
  intro ω hw H
  have hi' (b) : rows x ω ∉ bad b (Y ω) := fun h => hw (Set.mem_iUnion.mpr ⟨b,h⟩)
  have he := hp (Y ω) (rows x ω) (fun b => le_of_not_gt (hi' b))
  have eq : Function.update (Y ω) x (rows x ω) = (fun y => rows y ω) := by
    funext y
    by_cases h : y = x
    · subst y; simp
    · simp [Y,h]
  rw [eq] at he
  exact he
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Control the fitted direction simultaneously for all rows using independent sample blocks. -/
theorem fitted_check_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  iIndepFun (fun x ω i => X x i ω) μ →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let z := Real.log (6 * Fintype.card S * Fintype.card A / δ) / N
    directionalCheck (sampledKernel X ω) P γ z (topV (sampledKernel X ω) r γ) := by
  intro hs ha hx hi hj hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  let m := (Fintype.card S:ℝ) * Fintype.card A
  let L := Real.log (6 * Fintype.card S * Fintype.card A / δ)
  have hm : 1 ≤ m := by
    unfold m
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hd).mpr (by unfold m at hm; linarith))
  have expL : Real.exp (-L) = δ / (6*m) := by
    unfold L m
    rw [Real.exp_neg,Real.exp_log (by positivity),inv_div,mul_assoc]
  have hbudget : m * (3 * (2 * Fintype.card S * (Fintype.card A:ℝ) *
      Real.exp (-(2*L)))) ≤ δ := by
    rw [show -(2*L) = -L + -L by ring,Real.exp_add,expL,mul_assoc (2:ℝ) (Fintype.card S:ℝ) (Fintype.card A:ℝ)]
    change m * (3 * (2*m*(δ/(6*m)*(δ/(6*m))))) ≤ δ
    have hm0 : 0 < m := by linarith
    field_simp
    nlinarith
  choose E he hp h using (fun x => fitted_row μ P X r γ hx hi hj hl hr hγ hlt hL x)
  have hme := MeasurableSet.iUnion he
  refine ⟨(⋃ x,E x)ᶜ,hme.compl,?_,?_⟩
  · have a := (measureReal_iUnion_fintype_le (μ := μ) E).trans
      (sum_le_sum (fun x _ => hp x))
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Nat.cast_mul] at a
    linarith only [a.trans hbudget,probReal_add_probReal_compl (μ := μ) hme]
  · intro ω hw z x
    exact h x ω (fun k => hw (Set.mem_iUnion.mpr ⟨x,k⟩))
end

end BanditRLProof.DiscountedRL
