import BanditRLProof.RL.GenerativeLSVI
import BanditRLProof.RL.OfflineCoverage
/-!
Agarwal et al., June 27, 2026, Theorem 3.5, printed pp. 42-43.
The inputs may vary by date. We hold the schedule fixed and take
independent samples within and across dates. A joint residual event
also applies to continuation maps preserving intervals containing zero.
-/

open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl
namespace BanditRLProof.FixedRegression
section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}

/-- Independent product draws with a fixed input schedule varying by date. -/
noncomputable def dataLaw (M : Model S A) (H : ℕ) (a : ℕ → Fin n → S × A) (seed : S) :
    ℕ → Measure (ℕ → Fin n → S)
  | 0 => Measure.dirac (fun _ _ => seed)
  | k+1 => ((dataLaw M H a seed k).prod (rowLaw (M.P (H-1-k)) (a (H-1-k)))).map
      (fun w => Function.update w.1 (H-1-k) w.2)

/-- Measurable continuations preserving intervals containing zero and admitting linear backups. -/
def compatible (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (V : ℕ → (Fin d → ℝ) → S → ℝ) : Prop :=
  ∀ h < H,
    Measurable (Function.uncurry (V (h+1))) ∧
    (∀ w l b, l ≤ 0 → 0 ≤ b → (∀ z, table φ w z ∈ Set.Icc l b) → ∀ y, V (h+1) w y ∈ Set.Icc l b) ∧
    ∀ w, ∃ u, ∀ z, u ⬝ᵥ φ z = backup (M.P h) (M.r h) (V (h+1) w) z

/-- Backward inverse fits at the date-specific rows with a chosen continuation rule. -/
noncomputable def offlineAt (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : ℕ → Fin n → S × A) (V : ℕ → (Fin d → ℝ) → S → ℝ) (ω : ℕ → Fin n → S) :=
  datedFit H (fun h u => regStep φ (M.r h) (a h) (V (h+1) u) (ω h))

/-- Simultaneous squared residual bounds for a suffix of decision dates. -/
def reliable (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : ℕ → Fin n → S × A) (V : ℕ → (Fin d → ℝ) → S → ℝ) (η : ℝ) (k : ℕ) :
    Set (ℕ → Fin n → S) :=
  {ω | ∀ h < H, H ≤ h+k →
    accurate φ (M.P h) (M.r h) (a h)
      (V (h+1) (offlineAt M H φ a V ω (h+1))) (ω h) (η^2)}

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : ℕ → Fin n → S × A) (V : ℕ → (Fin d → ℝ) → S → ℝ)

/-- The offline product sampling procedure preserves unit mass. -/
instance data_probability (seed : S) (k : ℕ) :
    IsProbabilityMeasure (dataLaw M H a seed k) := by
  induction k with
  | zero => rw [dataLaw]; infer_instance
  | succ k ih =>
    rw [dataLaw]
    exact Measure.isProbabilityMeasure_map (write_measurable _).aemeasurable

/-- Constant input schedules recover the sampling law of the generative construction. -/
theorem repeated_design (x : Fin n → S × A) (seed : S) (k : ℕ) :
    dataLaw M H (fun _ => x) seed k = batchLaw M H x seed k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [dataLaw,batchLaw,ih]

/-- Compute each coefficient using the next value rule and the current batch. -/
theorem offline_step (ω : ℕ → Fin n → S) {h : ℕ} (hh : h < H) :
    offlineAt M H φ a V ω h = regStep φ (M.r h) (a h)
      (V (h+1) (offlineAt M H φ a V ω (h+1))) (ω h) :=
  datedFit_step H _ hh

/-- A coefficient depends measurably on the data and is unchanged by earlier observations. -/
theorem offline_adapted (hc : compatible M H φ V) (i : ℕ) (hi : i ≤ H) :
    Measurable (fun ω => offlineAt M H φ a V ω i) ∧
    ∀ h < i, ∀ (ω : ℕ → Fin n → S) (y : Fin n → S),
      offlineAt M H φ a V (Function.update ω h y) i = offlineAt M H φ a V ω i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have hz (ω) : offlineAt M H φ a V ω H = 0 := by simp [offlineAt,datedFit,reverseFit]
    simp only [hz]
    exact ⟨measurable_const,fun _ _ _ _ => trivial⟩
  | of_succ i hi ih =>
    have ht : i < H := hi
    constructor
    · simp_rw [offline_step M H φ a V _ ht]
      have hω : Measurable (fun ω : ℕ → Fin n → S => ω i) := measurable_pi_apply i
      have h := measurable_update φ (M.r i) (a i) (V (i+1)) (hc i ht).1
      have hm := h.comp (ih.1.prodMk hω)
      exact hm
    · intro h hlt ω y
      rw [offline_step _ _ _ _ _ _ ht, offline_step M H φ a V ω ht,
        Function.update_of_ne hlt.ne', ih.2 h (by omega) ω y]

/-- Each residual constraint is measurable as a pullback of a full rank regression event. -/
theorem measurable_reliable (hc : compatible M H φ V) (hn : 0 < n)
    (hg : ∀ h < H, IsUnit (moment (φ ∘ a h))) (η : ℝ) (k : ℕ) :
    MeasurableSet (reliable M H φ a V η k) := by
  unfold reliable
  simp only [Set.setOf_forall]
  refine MeasurableSet.iInter fun h => MeasurableSet.iInter fun hh =>
    MeasurableSet.iInter fun _ => ?_
  have ht := measurable_accurate φ (M.P h) (M.r h) (a h) (V (h+1)) (η^2)
    hn (hg h hh) (hc h hh).1 (hc h hh).2.2
  have hω : Measurable (fun ω : ℕ → Fin n → S => ω h) := measurable_pi_apply h
  have result := ((offline_adapted M H φ a V hc (h+1) hh).1.prodMk hω) ht
  exact result
end

section
/-- Absorb the coverage factor into the accuracy parameter of the budget calculation. -/
theorem offline_radius {H d n : ℕ} [NeZero d] {κ ε δ : ℝ}
    (hH : 0 < H) (hk : 1 ≤ κ) (he : 0 < ε) (hd : 0 < δ) (hd' : δ < 1)
    (hn : 32 * κ * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n) :
    0 < n ∧ κ * (d:ℝ) * (if H=1 then 0 else (H:ℝ))^2 *
      (Real.sqrt d + Real.sqrt (2 * Real.log (1/(δ/H))))^2 / n ≤ (ε / (2*H))^2 := by
  have hk' : 0 < κ := zero_lt_one.trans_le hk
  have hε : 0 < ε / Real.sqrt κ := by positivity
  have h : 32 * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / (ε / Real.sqrt κ)^2 ≤ n := by
    rw [div_pow, Real.sq_sqrt hk'.le, div_div_eq_mul_div]
    convert hn using 1
    ring
  refine ⟨budget_positive hH hε hd hd' h,?_⟩
  have hr := mul_le_mul_of_nonneg_left (budget_radius hH hε hd hd' h) hk'.le
  rw [div_pow, div_pow,Real.sq_sqrt hk'.le] at hr
  convert hr using 1
  · ring
  · field_simp
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : ℕ → Fin n → S × A) (V : ℕ → (Fin d → ℝ) → S → ℝ)

/-- Read the successful inverse fit as an absolute Bellman residual bound. -/
theorem offline_residual {ω : ℕ → Fin n → S} {η : ℝ} (he : 0 ≤ η)
    {k : ℕ} (hw : ω ∈ reliable M H φ a V η k)
    (h : ℕ) (hh : h < H) (hk : H ≤ h+k) (z : S × A) :
    |table φ (offlineAt M H φ a V ω h) z -
      backup (M.P h) (M.r h) (V (h+1) (offlineAt M H φ a V ω (h+1))) z| ≤ η := by
  rw [offline_step M H φ a V ω hh]
  exact (sq_le_sq.mp (hw h hh hk z)).trans_eq (abs_of_nonneg he)

/-- Each successful date enlarges the allowed prediction interval by one reward and a residual. -/
theorem offline_range (hc : compatible M H φ V) {ω : ℕ → Fin n → S} {η : ℝ} (he : 0 ≤ η)
    {k : ℕ} (hw : ω ∈ reliable M H φ a V η k) (h : ℕ) (hh : h ≤ H) (hk : H ≤ h+k) :
    ∀ z, table φ (offlineAt M H φ a V ω h) z ∈
      Set.Icc (-((H-h:ℕ):ℝ)*η) (((H-h:ℕ):ℝ)*(1+η)) := by
  induction hh using Nat.decreasingInduction with
  | self => simp [offlineAt,datedFit,reverseFit,table]
  | of_succ h hh ih =>
    intro z
    let m : ℝ := ((H-(h+1):ℕ):ℝ)
    let f := V (h+1) (offlineAt M H φ a V ω (h+1))
    have hm : Measurable f := (hc h hh).1.comp measurable_prodMk_left
    have hb : ∀ y, f y ∈ Set.Icc (-m*η) (m*(1+η)) :=
      (hc h hh).2.1 _ _ _ (mul_nonpos_of_nonpos_of_nonneg (by unfold m; simp) he)
        (by unfold m; positivity) (ih (by omega))
    have hi : Integrable f (M.P h z) :=
      Integrable.of_mem_Icc _ _ hm.aemeasurable (Filter.Eventually.of_forall hb)
    have hmean := (convex_Icc (𝕜 := ℝ) (-m*η) (m*(1+η))).integral_mem
      isClosed_Icc (Filter.Eventually.of_forall hb) hi
    have hr := abs_le.mp (offline_residual M H φ a V he hw h hh hk z)
    unfold backup at hr
    have ht : ((H-h:ℕ):ℝ) = m+1 := by
      rw [show H-h = H-(h+1)+1 by omega,Nat.cast_add,Nat.cast_one]
    rw [ht]
    have h1 := M.bounds h z
    constructor <;> linarith only [hmean.1,hmean.2,hr.1,hr.2,h1.1,h1.2]
end

section
open scoped NNReal
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : ℕ → Fin n → S × A) (V : ℕ → (Fin d → ℝ) → S → ℝ)

/-- Condition on a fixed successful suffix. The current design needs only the leverage cap. -/
theorem extend_offline [NeZero d] (hc : compatible M H φ V)
    {κ ε δ : ℝ} (hH : 0 < H) (hk : 1 ≤ κ) (he : 0 < ε) (he' : ε < 1)
    (hd : 0 < δ) (hd' : δ < 1)
    (hn : 32 * κ * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n)
    (k h : ℕ) (hx : h+k+1 = H)
    (hg : (moment (φ ∘ a h)).PosDef)
    (hl : ∀ z, φ z ⬝ᵥ ((moment (φ ∘ a h))⁻¹ *ᵥ φ z) ≤ κ * d)
    (ω : ℕ → Fin n → S) (hw : ω ∈ reliable M H φ a V (ε/(2*H)) k) :
    1 - δ/H ≤ (rowLaw (M.P h) (a h)).real
      {y | Function.update ω h y ∈ reliable M H φ a V (ε/(2*H)) (k+1)} := by
  let η := ε/(2*H)
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hh : h < H := by omega
  have hη : η ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have h0 : 0 ≤ η := by unfold η; positivity
  let u := offlineAt M H φ a V ω (h+1)
  let σ : ℝ≥0 := if H=1 then 0 else H
  have eq : (σ:ℝ) = if H=1 then 0 else (H:ℝ) := by simp [σ,apply_ite NNReal.toReal]
  have ht := offline_range M H φ a V hc h0 hw (h+1) hh (by omega)
  rw [show H-(h+1) = k by omega] at ht
  have hr := (hc h hh).2.1 u _ _ (mul_nonpos_of_nonpos_of_nonneg (by simp) h0)
    (by positivity) ht
  have hb : ∀ y, V (h+1) u y ∈ Set.Icc (-(k:ℝ)*η) (-(k:ℝ)*η+2*σ) := by
    intro y
    refine ⟨(hr y).1,(hr y).2.trans ?_⟩
    rw [eq]
    split
    · rw [show k = 0 by omega]
      simp
    · have hle : (k:ℝ) ≤ H := by exact_mod_cast (show k ≤ H by omega)
      nlinarith [mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg (α := ℝ) k)]
  have hm : Measurable (V (h+1) u) := (hc h hh).1.comp measurable_prodMk_left
  obtain ⟨hpos,rad⟩ := offline_radius hH hk he hd hd' hn
  have hdH : δ/H < 1 := (div_lt_one (by positivity)).mpr (hd'.trans_le h1)
  apply (offline_fit φ (M.P h) (M.r h) (a h) (V (h+1) u) _ σ (δ/H) κ hpos hk
    hg hl hm hb ((hc h hh).2.2 u) (by positivity) hdH).trans
  apply measureReal_mono _ (measure_ne_top _ _)
  intro y hy i hi hi'
  rw [(offline_adapted M H φ a V hc (i+1) hi).2 h (by omega) ω y]
  by_cases ha : i = h
  · subst i
    rw [Function.update_self]
    intro z
    apply (hy z).trans
    rw [eq]
    exact rad
  rw [Function.update_of_ne ha]
  exact hw i hi (by omega)
end

section
/-- One event controls all dates for any fixed compatible sequence of continuations. -/
theorem offline_uniform :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ} [NeZero d]
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) (a : ℕ → Fin n → S × A)
    (V : ℕ → (Fin d → ℝ) → S → ℝ) (seed : S) (ε δ : ℝ),
    0 < H → compatible M H φ V → D.PosDef → (∀ z, φ z ⬝ᵥ (D⁻¹ *ᵥ φ z) ≤ (d:ℝ)) →
    covered φ D κ H a → 0 < ε → ε < 1 → 0 < δ → δ < 1 →
    32 * κ * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n →
    let E := reliable M H φ a V (ε / (2*H)) H
    MeasurableSet E ∧ 1 - δ ≤ (dataLaw M H a seed H).real E := by
  intro S A _ _ d n _ M H φ D κ a V seed ε δ hH hc hD hv ha he he' hd hd' hn E
  have hG := coverage_cap φ D κ H a hD hv ha
  have hp := (offline_radius hH ha.1 he hd hd' hn).1
  let G := reliable M H φ a V (ε/(2*H))
  have hmeas : ∀ k, MeasurableSet (G k) :=
    measurable_reliable M H φ a V hc hp (fun i hi => (hG i hi).1.isUnit) _
  have aux (k : ℕ) (hk : k ≤ H) :
      1 - k*(δ/H) ≤ (dataLaw M H a seed k).real (G k) := by
    induction k with
    | zero =>
      have hz : G 0 = Set.univ := by
        apply Set.eq_univ_of_forall
        intro ω h hh hi
        omega
      simp [hz]
    | succ k ih =>
      let h := H-1-k
      have hx : h+k+1 = H := by unfold h; omega
      obtain ⟨hg,hl⟩ := hG h (by omega)
      let F := fun w : (ℕ → Fin n → S) × (Fin n → S) => Function.update w.1 h w.2
      have hF : Measurable F := write_measurable _
      have hprod := fresh_product (dataLaw M H a seed k) (rowLaw (M.P h) (a h))
        (G k) (F ⁻¹' G (k+1)) (hmeas k) (hF (hmeas _)) (δ/H) (by positivity)
        (extend_offline M H φ a V hc hH ha.1 he he' hd hd' hn k h hx hg (fun z => (hl z).1))
      rw [dataLaw,Measure.real,Measure.map_apply hF (hmeas _)]
      apply le_trans _ hprod
      push_cast
      linarith only [ih (by omega)]
  refine ⟨hmeas H,?_⟩
  have h0 : (H:ℝ) ≠ 0 := by positivity
  simpa only [mul_div_cancel₀ _ h0] using aux H le_rfl
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d n : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (a : ℕ → Fin n → S × A) (V : ℕ → (Fin d → ℝ) → S → ℝ)

/-- Finite maxima are compatible under linear Bellman completeness. -/
theorem max_compatible [Finite A] [Nonempty A] (hm : Measurable φ)
    (hc : closedBackups M H φ) :
    compatible M H φ (fun _ w => envelope (table φ w)) := by
  intro h hh
  refine ⟨joint_envelope φ hm,?_,hc h hh⟩
  intro w l b _ _ hw y
  let j := Classical.arbitrary A
  exact ⟨(hw (y,j)).1.trans (le_ciSup (Set.finite_range
      (fun i => table φ w (y,i))).bddAbove j), ciSup_le (fun i => (hw (y,i)).2)⟩

/-- With full rank at every date, all minimizing trajectories agree on the decision dates. -/
theorem offline_unique (hn : 0 < n) (hg : ∀ h < H, IsUnit (moment (φ ∘ a h)))
    (ω : ℕ → Fin n → S) (w : ℕ → Fin d → ℝ)
    (hw : follows (m := fun _ => n) H φ (fun h => observations M (a h) ω h) w)
    (h : ℕ) (hh : h ≤ H) :
    w h = offlineAt M H φ a (fun _ u => envelope (table φ u)) ω h := by
  have hr := (inverse_run (m := fun _ => n) H φ (fun h => observations M (a h) ω h)
    (fun i hi => ⟨hn,hg i hi⟩) w).mp hw
  induction hh using Nat.decreasingInduction with
  | self => simp [hr.1,offlineAt,datedFit,reverseFit]
  | of_succ h hh ih =>
    rw [hr.2 h hh,ih,offline_step M H φ a _ ω hh]
    rfl

/-- The linear residual comparison gives a sufficient fourth-power offline sample bound. -/
theorem offline_planning :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d n : ℕ} [NeZero d] (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) (a : ℕ → Fin n → S × A)
    (seed : S) (ε δ : ℝ),
    0 < H → Measurable φ → closedBackups M H φ →
    D.PosDef → (∀ z, φ z ⬝ᵥ (D⁻¹ *ᵥ φ z) ≤ (d:ℝ)) → covered φ D κ H a →
    0 < ε → ε < 1 → 0 < δ → δ < 1 →
    32 * κ * (H:ℝ)^4 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n →
    ∃ E, MeasurableSet E ∧ 1 - δ ≤ (dataLaw M H a seed H).real E ∧
      ∀ ω ∈ E,
        (∃ w, follows (m := fun _ => n) H φ (fun h => observations M (a h) ω h) w) ∧
        ∀ w, follows (m := fun _ => n) H φ (fun h => observations M (a h) ω h) w →
          (∃ f : ℕ → S → A, (∀ h, Measurable (f h)) ∧
            ∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) ∧
          ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
            (∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) →
            ∀ (μ : Measure S) [IsProbabilityMeasure μ] (q : Past S A),
              (∫ y, envelope (atStage M H 0) y -
                runV (reverseData M H) (dated H f hf) H q y ∂μ) ≤ ε := by
  intro S A _ _ _ _ d n _ M H φ D κ a seed ε δ hH hm hc hD hv ha he he' hd hd' hn
  let V := fun (_ : ℕ) (w : Fin d → ℝ) => envelope (table φ w)
  have hV : compatible M H φ V := max_compatible M H φ hm hc
  have hG := coverage_cap φ D κ H a hD hv ha
  have hp := (offline_radius hH ha.1 he hd hd' hn).1
  obtain ⟨hE,hprob⟩ := offline_uniform M H φ D κ a V seed ε δ hH hV hD hv ha he he' hd hd' hn
  refine ⟨_,hE,hprob,?_⟩
  intro ω hw
  have hl := fitted (m := fun _ => n) H φ (fun h => observations M (a h) ω h) hm
  refine ⟨hl.1,?_⟩
  intro w hfit
  obtain ⟨hz,hg⟩ := hl.2 w hfit
  refine ⟨hg,?_⟩
  intro f hf ht μ _ q
  let Q := fun h => table φ (w h)
  have hη : 0 ≤ ε/(2*H) := by positivity
  have hi := offline_unique M H φ a hp (fun h hh => (hG h hh).1.isUnit) ω w hfit
  have hmeas : ∀ h ≤ H, Measurable (envelope (Q h)) := by
    intro h _
    apply measurable_envelope
    unfold Q table dotProduct
    fun_prop
  have hr := countable_actions (reverseData M H) H
  have hres := residual_bound M H (ε/(2*H)) Q hη hr hmeas hz (by
    intro h hh z
    unfold Q
    rw [hi h hh.le, hi (h+1) hh]
    exact offline_residual M H φ a V hη hw h hh (by omega) z)
  have hdom (y) : envelope (atStage M H 0) y -
      runV (reverseData M H) (dated H f hf) H q y ≤ ε := by
    apply (hres.2 f hf ht q y).1.trans
    exact le_of_eq (mul_div_cancel₀ _ (by positivity : 2*(H:ℝ) ≠ 0))
  have hopt : Integrable (envelope (atStage M H 0)) μ :=
    envelope_int (reverseData M H) hr (H-0) (by omega) μ
  have hj := runV_int (reverseData M H) (dated H f hf) H q μ
  simpa only [integral_const,probReal_univ,one_smul,Pi.sub_apply] using
    integral_mono (hopt.sub hj) (integrable_const ε) hdom

/-- Theorem 3.5 under the stated independent product interpretation and original horizon power. -/
theorem offline_source :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Finite A] [Nonempty A]
    {d n : ℕ} [NeZero d] (M : Model S A) (H : ℕ) (φ : S × A → Fin d → ℝ)
    (D : Matrix (Fin d) (Fin d) ℝ) (κ : ℝ) (a : ℕ → Fin n → S × A)
    (seed : S) (ε δ c : ℝ),
    0 < H → Measurable φ → closedBackups M H φ →
    D.PosDef → (∀ z, φ z ⬝ᵥ (D⁻¹ *ᵥ φ z) ≤ (d:ℝ)) → covered φ D κ H a →
    0 < ε → ε < 1 → 0 < δ → δ < 1 →
    32 ≤ c → c * κ * (H:ℝ)^6 * (d:ℝ)^2 * Real.log (H / δ) / ε^2 ≤ n →
    ∃ E, MeasurableSet E ∧ 1 - δ ≤ (dataLaw M H a seed H).real E ∧
      ∀ ω ∈ E,
        (∃ w, follows (m := fun _ => n) H φ (fun h => observations M (a h) ω h) w) ∧
        ∀ w, follows (m := fun _ => n) H φ (fun h => observations M (a h) ω h) w →
          (∃ f : ℕ → S → A, (∀ h, Measurable (f h)) ∧
            ∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) ∧
          ∀ (f : ℕ → S → A) (hf : ∀ h, Measurable (f h)),
            (∀ h < H, ∀ y b, table φ (w h) (y,b) ≤ table φ (w h) (y,f h y)) →
            ∀ (μ : Measure S) [IsProbabilityMeasure μ] (q : Past S A),
              (∫ y, envelope (atStage M H 0) y -
                runV (reverseData M H) (dated H f hf) H q y ∂μ) ≤ ε := by
  intro S A _ _ _ _ d n _ M H φ D κ a seed ε δ c hH hm hc hD hv ha he he' hd hd' hc' hn
  apply offline_planning M H φ D κ a seed ε δ hH hm hc hD hv ha he he' hd hd'
  have hlog : 0 ≤ Real.log (H / δ) := Real.log_nonneg ((one_le_div hd).mpr
    (hd'.le.trans (by exact_mod_cast hH : (1:ℝ) ≤ H)))
  have hk : 0 ≤ κ := zero_le_one.trans ha.1
  have h0 : 0 ≤ c := by linarith
  apply le_trans _ hn
  gcongr <;> norm_num
  omega
end

end BanditRLProof.FixedRegression
